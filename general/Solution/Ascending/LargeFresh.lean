module

public import Solution.Ascending.BankOrientation
public import Solution.Ascending.GeneratedCertificates
import Solution.Parameters
import Mathlib.Tactic

/-! A fresh crossing at a large merger is certified using the new long
labels and either an upper box, a connector bank, or a child shift. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem large_fresh {t : Trace G} {i : ℕ} (ha : a.valid) (hp : a.prefixOK i (t.entry i))
    (hs : a.bandStep t i) {C S : Shore G} (hc : a.large i C)
    (hex : G.exposed a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1))) S)
    (hF : (a.fresh t i C S).Nonempty) : ∃ P, a.freshPenalty t i C S P ∧
      a.cert (i+1) (t.bought (i+1)) S (4*(rho : ℝ) + if C ∈ t.saving i then (tinyT : ℝ) else 0) P := by
  obtain ⟨f,hfe,hcut⟩ := hex
  let A := t.entry i
  let B := t.bought (i+1)
  let F := a.fresh t i C S
  let long := a.longLabels i C (t.connectors i C) F
  let err : ℝ := if C ∈ t.saving i then (tinyT : ℝ) else 0
  let L := G.cut (a.reserve (i+1) B ∪ a.rest (i+1)) S
  have hf : f ∈ G.internal B C := by
    obtain ⟨e,he⟩ := hF
    obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
    obtain ⟨_,hL,hR⟩ := mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1
    have hC : C ∈ G.components B := hs.2.2.1.2.2.symm ▸ hc.1
    exact G.internal_of_connected_crossing hC hL hR hsep hcut
  have hcount : 2 ≤ (a.kids i C).card := (by decide : 2 ≤ 3).trans (a.large_kids_card hc)
  have hreal : (0 : ℝ) ≤ rho := by exact_mod_cast rho_pos.le
  have hbound {v : Shore G} (hv : v ∈ a.kids i C) (hgood : a.eligibleChild i v) :
      G.mass a.x (G.cut univ v) - 2 ≤ 2*(rho : ℝ) := by
    rw [G.mass_cut_eq_halfSlack a.x (a.kid_proper i C hcount v hv).2]
    linarith only [hgood.1]
  have hmass {D₁ D₂ : Edges G} (h : D₁ ⊆ D₂) : G.mass a.x D₁ ≤ G.mass a.x D₂ :=
    sum_le_sum_of_subset_of_nonneg h (fun e _ _ => (ha.1.2.2.2.1.1.1 e).1)
  obtain ⟨hlong,ht⟩ := a.cut_fresh_chain_tests ha hp hs hc hcut hf hfe hF
  have hlong' : G.mass a.x long ≤ err := hlong
  have hgen : ∀ {P}, a.freshPenalty t i C S P →
      G.generated 2 (fun x => G.mass x L + G.evalPenalty P x - 1) := by
    intro P hP
    apply a.fresh_generated hc hcut hP (a.cut_basic_subset ha hp hs hc.1 hcut hf)
    intro v hv hvc
    obtain ⟨e,he⟩ := hvc
    obtain ⟨he,hsep⟩ := (G.mem_cut_iff _ _ _).mp he
    have heq : e = f := mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr
      ⟨hs.1 (mem_filter.mp he).1,hsep⟩)
    exact a.cut_away_subset ha hp hs hc.1 hcut hf hv (heq ▸ he)
  have hdone {P : Penalty G} (hP : a.freshPenalty t i C S P)
      (hc : ∀ v ∈ P.cuts, G.proper v) (hle : G.evalPenalty P a.x ≤ 4*(rho : ℝ)+err) :
      ∃ Q, a.freshPenalty t i C S Q ∧ a.cert (i+1) B S (4*(rho : ℝ)+err) Q :=
    ⟨P,hP,Climb.cert_of_generated G ha hc hle (hgen hP)⟩
  rcases ht with ⟨hold,hbank⟩ | ⟨v,hv,hgood,hvcut,h₁,h₂,haway⟩
  · by_cases hEq : F = long
    · let P : Penalty G := ⟨long.sort (· ≤ ·),[]⟩
      have hP : a.freshPenalty t i C S P := by
        unfold freshPenalty
        dsimp only
        rw [ite_eq_left hold,ite_eq_left hEq]
      apply hdone hP (by simp [P])
      rw [show P = ⟨long.sort (· ≤ ·),[]⟩ from rfl,evalPenalty_sorted]
      simp only [List.map_nil,List.sum_nil,add_zero]
      linarith only [hlong',hreal]
    · rcases hbank with hEq' | ⟨v,hv,w,hw,hne,hvgood,hwgood,hb⟩
      · exact (hEq hEq').elim
      have hfbank : f ∈ G.betweenParts v w := hb (mem_union_left _ (hcut ▸ mem_singleton_self f))
      have hfc : f ∈ G.cut univ S := G.cut_mono (subset_univ _) S (hcut ▸ mem_singleton_self f)
      have useBank {v w : Shore G} (hv : v ∈ a.kids i C) (hw : w ∈ a.kids i C)
          (hvS : v ⊆ S) (hwS : Disjoint w S) (hvgood : a.eligibleChild i v)
          (hwgood : a.eligibleChild i w) (hb : G.cut B S ∪ (F \ long) ⊆ G.betweenParts v w) :
          ∃ P, a.freshPenalty t i C S P ∧ a.cert (i+1) B S (4*(rho : ℝ)+err) P := by
        let P : Penalty G := ⟨long.sort (· ≤ ·),[v,w]⟩
        have hP : a.freshPenalty t i C S P := by
          unfold freshPenalty
          dsimp only
          rw [ite_eq_left hold,ite_eq_right hEq]
          exact ⟨v,hv,w,hw,hvS,hwS,hvgood,hwgood,a.kids_union_proper hc hv hw,hb,rfl⟩
        apply hdone hP
        · intro U hU
          simp only [P,List.mem_cons,List.mem_nil_iff,or_false] at hU
          rcases hU with (rfl | rfl)
          · exact a.kid_proper i C hcount _ hv
          · exact a.kid_proper i C hcount _ hw
        · rw [show P = ⟨long.sort (· ≤ ·),[v,w]⟩ from rfl,evalPenalty_sorted]
          simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
          linarith only [hbound hv hvgood,hbound hw hwgood,hlong']
      rcases a.orient_bank hp hv hw hne hold hfc hfbank with ⟨hvS,hwS⟩ | ⟨hwS,hvS⟩
      · exact useBank hv hw hvS hwS hvgood hwgood hb
      · apply useBank hw hv hwS hvS hwgood hvgood
        simpa only [betweenParts,inter_comm] using hb
  · let P : Penalty G := ⟨(G.away long v).sort (· ≤ ·),[v]⟩
    have hold : G.cut A S ≠ ∅ := by
      intro h
      obtain ⟨e,he⟩ := hvcut
      exact notMem_empty e (h ▸ G.cut_mono (filter_subset _ _) S he)
    have hP : a.freshPenalty t i C S P := by
      unfold freshPenalty
      dsimp only
      rw [ite_eq_right hold]
      exact ⟨v,hv,hgood,hvcut,haway,a.kid_proper i C hcount v hv,h₁,h₂,rfl⟩
    apply hdone hP
    · intro U hU
      simp only [P,List.mem_cons,List.mem_nil_iff,or_false] at hU
      subst U
      exact a.kid_proper i C hcount v hv
    · rw [show P = ⟨(G.away long v).sort (· ≤ ·),[v]⟩ from rfl,evalPenalty_sorted]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      have hm := hmass (filter_subset (fun e => (G.ends e).1 ∉ v ∧ (G.ends e).2 ∉ v) long)
      change G.mass a.x (G.away long v) ≤ G.mass a.x long at hm
      linarith only [hbound hv hgood,hlong',hm,hreal]

end WeightedECSS.Graph.Climb
