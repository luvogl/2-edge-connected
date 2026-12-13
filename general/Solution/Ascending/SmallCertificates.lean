module

public import Solution.Ascending.SmallFresh
import Solution.Graph.ComponentEdges
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! A new small-merger bridge starts from the original cut and an upper box.
An old bridge carries its earlier certificate and appends the fresh labels. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

namespace Graph

variable (G : Graph)

theorem proper_of_cut_nonempty {A : Edges G} {S : Shore G} (h : (G.cut A S).Nonempty) :
    G.proper S := by
  obtain ⟨e,he⟩ := h
  have hc := (G.mem_cut_iff A S e).mp he |>.2
  constructor
  · by_contra! h
    simp [h] at hc
  · intro hm
    simp [hm] at hc

theorem mass_cut_erase_ge_one (S : Shore G) {f : E G} (hf : f ∈ G.cut univ S)
    {x : Point G} (hx : G.boxed x) : 1 ≤ G.mass x ((G.cut univ S).erase f) := by
  have hc := hx.2 S (G.proper_of_cut_nonempty ⟨f,hf⟩)
  have he : G.mass x (G.cut univ S) =
      x f + G.mass x ((G.cut univ S).erase f) := by
    conv_lhs => unfold mass; rw [← insert_erase hf,sum_insert (notMem_erase _ _)]
    rfl
  rw [he] at hc
  linarith only [hc,(hx.1 f).2]

theorem evalPenalty_append_coords (P : Penalty G) (D : Edges G) (y : Point G) :
    G.evalPenalty ⟨P.coords ++ D.sort (· ≤ ·),P.cuts⟩ y = G.evalPenalty P y + G.mass y D := by
  have h : ((D.sort (· ≤ ·)).map y).sum = G.mass y D := by
    change (Multiset.map y ((D.sort (· ≤ ·) : List (E G)) : Multiset (E G))).sum = _
    rw [Finset.sort_eq]
    rfl
  simp only [evalPenalty,List.map_append,List.sum_append,h]
  ring

end Graph

/-- At every small merger, including a component that does not merge,
the next entry certificate follows the recorded history. -/
theorem Graph.Climb.small_step_certificates (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ)
    (ha : a.valid) (hres : t.residue < periodB) (hp : a.prefixOK i (t.entry i))
    (hinv : a.invariant i (t.entry i) (Climb.age t i) (t.flags i) (a.entryPenalty t i))
    (hs : a.bandStep t i) (C : Shore G) (hC : C ∈ a.parts (i+1))
    (hr : (a.kids i C).card ≤ largeL) :
    a.invariantAt (i+1) (t.bought (i+1)) C (Climb.age t i + 1) (C ∈ t.flags (i+1))
      (a.postPenalty t i) := by
  let A := t.entry i
  let B := t.bought (i+1)
  let L₀ := a.reserve i A ∪ a.rest i
  let L := a.reserve (i+1) B ∪ a.rest (i+1)
  let j := Climb.age t i
  let b := penaltyBound j (C ∈ t.flags (i+1))
  have hsmall : ¬ a.large i C := fun h => (not_lt_of_ge hr) h.2
  have hnew : penaltyBound (j+1) (C ∈ t.flags (i+1)) = (1+4*(largeL : ℝ))*b := by
    unfold b penaltyBound
    rw [pow_succ]
    ring
  intro S hex hcross
  obtain ⟨f,hf,hS⟩ := hex
  have hc : f ∈ G.internal B C := by
    obtain ⟨e,he⟩ := hcross
    have hs' := G.cut_mono (filter_subset _ _) S he
    have hef := mem_singleton.mp (hS ▸ hs')
    exact hef ▸ ((G.mem_cut_iff _ _ _).mp he).1
  let F := a.fresh t i C S
  obtain ⟨hfold,hbudget⟩ := a.small_fresh ha hres hp hinv hs hC hr hS hc hf
  by_cases hOld : G.cut A S = ∅
  · have hF : F = ∅ := by
      by_contra hF
      have hh := hfold (nonempty_iff_ne_empty.mpr hF)
      simp [show G.cut (t.entry i) S = ∅ from hOld] at hh
    refine ⟨⟨[],[]⟩,⟨C,hC,hcross,?_⟩,?_⟩
    · have hOld' : G.cut (t.entry i) S = ∅ := hOld
      have hF' : a.fresh t i C S = ∅ := hF
      simp [hsmall,hOld',hF']
    · have hsubset := a.cut_basic_subset ha hp hs hC hS hc hOld
      rw [show a.fresh t i C S = ∅ from hF,union_empty] at hsubset
      have hfcutS : f ∈ G.cut univ S := G.cut_mono (subset_univ B) S (hS ▸ mem_singleton_self f)
      have hold (y : Point G) (hy : G.boxed y) : 1 ≤ G.mass y (G.cut L S) :=
        (G.mass_cut_erase_ge_one S hfcutS hy).trans
          (sum_le_sum_of_subset_of_nonneg hsubset (fun e _ _ => (hy.1 e).1))
      refine ⟨by simp,?_,?_,?_⟩
      · simp only [evalPenalty,List.map_nil,List.sum_nil,add_zero]
        exact sub_nonneg.mpr (rho_le_penalty _ _)
      · simpa only [evalPenalty,List.map_nil,List.sum_nil,add_zero] using hold a.x ha.1.2.2.2.1.1
      · intro O hO
        refine ⟨?_,0,by simp [evalPenalty]⟩
        simpa only [evalPenalty,List.map_nil,List.sum_nil,add_zero] using
          hold (G.incidence O) (G.ordinary_incidence hO).1
  · have hcutA : G.cut A S = {f} := by
      apply Subset.antisymm ((G.cut_mono hs.1 S).trans_eq hS)
      obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hOld
      have hef := mem_singleton.mp (hS ▸ G.cut_mono hs.1 S he)
      exact singleton_subset_iff.mpr (hef ▸ he)
    have hExp := a.bandStep_old_exposed ha hp hs ⟨f,hf,hS⟩ (nonempty_iff_ne_empty.mpr hOld)
    obtain ⟨hfA,hfsep⟩ := (G.mem_cut_iff A S f).mp (hcutA ▸ mem_singleton_self f)
    let v := G.component A (G.ends f).1
    have hvA : v ∈ G.components A := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have hvC : v ⊆ C := G.component_subset_of_mem hs.1 (hs.2.2.1.2.2.symm ▸ hC) (mem_filter.mp hc).2.1
    have hv' : v ∈ a.parts i := hp.2.2 ▸ hvA
    have hv : v ∈ a.kids i C := mem_filter.mpr ⟨hv',hvC⟩
    have hcA : (G.cut (G.internal A v) S).Nonempty :=
      ⟨f,(G.mem_cut_iff _ _ _).mpr ⟨mem_filter.mpr ⟨hfA,
        (mem_component_iff G _ _ _).mpr (joined_refl G _ _),
        (mem_component_iff G _ _ _).mpr (joined_of_mem G hfA)⟩,hfsep⟩⟩
    obtain ⟨P,hP,hcert⟩ := hinv v (mem_filter.mp hv).1 S hExp hcA
    let Q : Penalty G := ⟨P.coords ++ F.sort (· ≤ ·),P.cuts⟩
    refine ⟨Q,⟨C,hC,hcross,?_⟩,?_⟩
    · have hOld' : G.cut (t.entry i) S ≠ ∅ := hOld
      simp only [hsmall,false_and,ite_false,ite_eq_right hOld']
      exact ⟨v,hv,hcA,P,hP,rfl⟩
    have hsub := a.cut_carry_subset ha hp hs hC hS hc hfA
    have hmove (y : Point G) (hy : ∀ e, 0 ≤ y e) :
        G.mass y (G.cut L₀ S) ≤ G.mass y (G.cut L S) + G.mass y F :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hy e)).trans (G.mass_union_le hy _ _)
    have hmon := penalty_mono_flag j (a.flag_small_transfer hs hC hsmall hv)
    have hPbound := hcert.2.1
    refine ⟨hcert.1,?_,?_,?_⟩
    · change G.evalPenalty Q a.x ≤ penaltyBound (j+1) (C ∈ t.flags (i+1)) - (rho : ℝ)
      rw [hnew,G.evalPenalty_append_coords]
      change _ ≤ b at hmon
      change G.mass a.x F ≤ 4*(largeL : ℝ)*b at hbudget
      change _ ≤ penaltyBound j (v ∈ t.flags i) - (rho : ℝ) at hPbound
      linarith only [hbudget,hPbound,hmon]
    · change 1 ≤ G.mass a.x (G.cut L S) + G.evalPenalty Q a.x
      rw [G.evalPenalty_append_coords]
      have h := hmove a.x (fun e => (ha.1.2.2.2.1.1.1 e).1)
      have hh := hcert.2.2.1
      change 1 ≤ G.mass a.x (G.cut L₀ S) + G.evalPenalty P a.x at hh
      linarith only [h,hh]
    · intro O hO
      obtain ⟨hh,n,hn⟩ := hcert.2.2.2 O hO
      let y := G.incidence O
      refine ⟨?_,n+(F ∩ O).card,?_⟩
      · have ht := hmove y (fun e => ((G.ordinary_incidence hO).1.1 e).1)
        change 1 ≤ G.mass y (G.cut L S) + G.evalPenalty Q y
        rw [G.evalPenalty_append_coords]
        change 1 ≤ G.mass y (G.cut L₀ S) + G.evalPenalty P y at hh
        linarith only [hh,ht]
      · rw [G.evalPenalty_append_coords,hn,G.mass_incidence,Nat.cast_add]

theorem small_certificates (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ)
    (h : a.ready t i) (hs : a.bandStep t i) (C : Shore G) (hc : C ∈ a.parts (i+1))
    (hr : (a.kids i C).card ≤ largeL) :
    a.invariantAt (i+1) (t.bought (i+1)) C (Climb.age t i + 1) (C ∈ t.flags (i+1))
      (a.postPenalty t i) :=
  Climb.small_step_certificates G a t i h.1 h.2.2.2.1.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 hs C hc hr

end WeightedECSS
