module

public import Solution.Frontier.FrontierRoutes
import Mathlib.Tactic

/-! Any fixed light label bypasses a consecutive block of the selected
demands. Use their minimal representatives to orient all three cuts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierRoutes
open Graph

variable (p : FrontierRoutes)

abbrev Family := p.a.demandFamily p.guess

lemma tested_of_need {i : p.Column} (h : p.need i = true) : p.ranks.shore i ∈ p.Family.tested := by
  by_contra hn
  change p.ranks.shore i ∉ p.a.tested p.guess at hn
  simp [need,inspected,hn] at h

private lemma representative_ranks {i j : p.Column}
    (hDir : p.order.finish i ≤ p.order.start j) {r s : p.Family.Rep}
    (hr : r.val ⊆ p.ranks.shore i) (hs : s.val ⊆ p.ranks.shore j) : p.ranks.rank r < p.ranks.rank s := by
  obtain ⟨v,hv⟩ := p.Family.family.nonempty r
  obtain ⟨w,hw⟩ := p.Family.family.nonempty s
  let v' : p.Leaf := ⟨v,p.ranks.shore_inside i (hr hv)⟩
  let w' : p.Leaf := ⟨w,p.ranks.shore_inside j (hs hw)⟩
  have hStart := (p.order.interval_of_member ((p.ranks.mem_projected j w').mpr (hs hw))).1
  have hFinish := (p.order.interval_of_member ((p.ranks.mem_projected i v').mpr (hr hv))).2
  have hLt : p.order.rank v' < p.order.rank w' := hFinish.trans_le (hDir.trans hStart)
  rcases lt_trichotomy (p.ranks.rank r) (p.ranks.rank s) with h | h | h
  · exact h
  · have he := p.ranks.rank_inj h
    have hh := (p.order.interval_of_member ((p.ranks.mem_projected j v').mpr (hs (he ▸ hv)))).1
    exact (hFinish.not_ge (hDir.trans hh)).elim
  · exact (hLt.asymm (p.ranks.ranks_agree p.all_singletons h hw hv)).elim

private lemma ready_at (i : p.Column) (hNeed : p.need i = true) (b : (p.a.detects (p.ranks.shore i)).Split)
    (e : E p.a.G) :
    p.ready i e = true ↔ e ∈ linksBetween p.a.G (originalPart p.a.G p.a.heavyLabels b.left)
      (originalPart p.a.G p.a.heavyLabels b.right) \ p.a.heavyLabels := by
  cases h : p.inspected i with
  | none => simp [need,h] at hNeed
  | some b' =>
    simp only [ready,h,Option.elim_some,decide_eq_true_eq]
    let A := p.Family
    have hTest : p.ranks.shore i ∈ A.tested := p.tested_of_need hNeed
    have hSame := b.unique_pair (b := b') (p.ranks.shore_inside i) p.a.expanded_nonneg p.a.expanded_lower
      p.a.expanded_border (A.tested_bound _ hTest)
    rcases hSame with ⟨hL,hR⟩ | ⟨hL,hR⟩
    · simp only [hL,hR]
    · simp only [hL,hR]
      rw [linksBetween_comm]

theorem consecutive_selected
    (hPivot : Nonempty p.Family.Rep → ∃ (pivot : p.Family.Rep) (flip : Bool)
      (hMax : ∀ r b, (p.Family.family.choice r b).right.card ≤ (p.Family.family.choice pivot flip).right.card),
      p.ranks = p.Family.rankByPivot pivot flip hMax)
    {i j k : p.Column} (hij : p.order.finish i ≤ p.order.start j)
    (hjk : p.order.finish j ≤ p.order.start k)
    (hi : p.need i = true) (hj : p.need j = true) (hk : p.need k = true)
    (e : E p.a.G) (hLeft : p.ready i e = true) (hRight : p.ready k e = true) :
    p.ready j e = true := by
  let A := p.Family
  have hI := p.tested_of_need hi
  have hJ := p.tested_of_need hj
  have hK := p.tested_of_need hk
  obtain ⟨r,hr⟩ := A.descendant_rep hI
  obtain ⟨s,hs⟩ := A.descendant_rep hJ
  obtain ⟨t,ht⟩ := A.descendant_rep hK
  obtain ⟨pivot,flip,hMax,hRank⟩ := hPivot ⟨r⟩
  have hRS : A.rank pivot flip r < A.rank pivot flip s := by
    have hh := p.representative_ranks hij hr hs
    rw [hRank] at hh
    exact hh
  have hST : A.rank pivot flip s < A.rank pivot flip t := by
    have hh := p.representative_ranks hjk hs ht
    rw [hRank] at hh
    exact hh
  obtain ⟨U,hUL,hUR⟩ := A.oriented_ancestor pivot flip hI hr
  obtain ⟨V,hVL,hVR⟩ := A.oriented_ancestor pivot flip hJ hs
  obtain ⟨W,hWL,hWR⟩ := A.oriented_ancestor pivot flip hK ht
  have hDis {u v : p.Column} (h : p.order.finish u ≤ p.order.start v) :
      Disjoint (p.ranks.shore u) (p.ranks.shore v) := by
    apply disjoint_left.mpr
    intro w hw hw'
    let w' : p.Leaf := ⟨w,p.ranks.shore_inside u hw⟩
    have hp := (p.order.interval_of_member ((p.ranks.mem_projected u w').mpr hw)).2
    have hq := (p.order.interval_of_member ((p.ranks.mem_projected v w').mpr hw')).1
    exact hp.not_ge (h.trans hq)
  have hL : U.left ⊆ V.left :=
    (A.selected_positions pivot flip hMax hI hJ (hDis hij) hr hs hRS U V hUL hVR).2.2.1.le
  have hR : W.right ⊆ V.right :=
    (A.selected_positions pivot flip hMax hJ hK (hDis hjk) hs ht hST V W hVL hWR).2.2.2.le
  have hUL := (p.ready_at i hi U e).mp hLeft
  have hWR := (p.ready_at k hk W e).mp hRight
  apply (p.ready_at j hj V e).mpr
  refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp hUL).2⟩
  have hLe {v : WeightedECSS.V p.a.G} (h : v ∈ originalPart p.a.G p.a.heavyLabels U.left) :
      v ∈ originalPart p.a.G p.a.heavyLabels V.left := (mem_originalPart _ _ _ _).mpr (hL ((mem_originalPart _ _ _ _).mp h))
  have hRi {v : WeightedECSS.V p.a.G} (h : v ∈ originalPart p.a.G p.a.heavyLabels W.right) :
      v ∈ originalPart p.a.G p.a.heavyLabels V.right := (mem_originalPart _ _ _ _).mpr (hR ((mem_originalPart _ _ _ _).mp h))
  have hV : Disjoint (originalPart p.a.G p.a.heavyLabels V.left) (originalPart p.a.G p.a.heavyLabels V.right) :=
    disjoint_left.mpr fun _ h h' => disjoint_left.mp V.disjoint ((mem_originalPart _ _ _ _).mp h) ((mem_originalPart _ _ _ _).mp h')
  rcases mem_linksBetween.mp (mem_sdiff.mp hUL).1 with h₁ | h₁ <;>
    rcases mem_linksBetween.mp (mem_sdiff.mp hWR).1 with h₂ | h₂
  · exact mem_linksBetween.mpr (Or.inl ⟨hLe h₁.1,hRi h₂.2⟩)
  · exact (disjoint_left.mp hV (hLe h₁.1) (hRi h₂.2)).elim
  · exact (disjoint_left.mp hV (hLe h₁.1) (hRi h₂.2)).elim
  · exact mem_linksBetween.mpr (Or.inr ⟨hLe h₁.1,hRi h₂.2⟩)

end WeightedECSS.Frontier.FrontierRoutes
