module

public import Model
import Solution.Graph.DegreeAccounting
import Solution.Paths.Branch
import Solution.Paths.LayeredMatching
import Solution.Paths.LayeredOutcomes
import Solution.Paths.Promotion
import Solution.Paths.Reduction
import Solution.Paths.ThreeWiseExistence
import Solution.Probability.Conditional

/-! Select a completed path outcome and lift it across the degree reduction. -/

public section
noncomputable section
open Finset hiding expect
set_option autoImplicit false

namespace BoundedWeights

open Graph

lemma exists_path_branch_distribution (G : Graph) (K : ℚ) (g : Guide G) (hx : G.pathContext K (realPoint g)) :
    ∃ w : List (Edges G × ℝ),
      (∀ a ∈ w, 0 ≤ a.2 ∧ G.pathOutcome (G.free ∪ a.1) ∧ a.1 ⊆ G.terminalLinks) ∧
        (w.map Prod.snd).sum = 1 ∧
        expect w (fun A => G.price A) ≤ G.z (realPoint g) ∧
        expect w (fun A => (G.components (G.free ∪ A)).card) ≤ G.pathBound K (realPoint g) := by
  obtain ⟨S,_,hS⟩ := exists_three_wise_state_list G K hx.1.1
  let states := S.map fun s => (s,1/(S.length : ℝ))
  obtain ⟨L,hL,hmean⟩ := exists_layered_path_outcomes G K g hx
  let w := conditionalLaw states L (fun o => o.2)
  refine ⟨w,?_,conditionalLaw_sum _ _ _ hS.2.1 (fun s => (hL s).1),?_⟩
  · intro a ha
    obtain ⟨d,hd,b,hb,rfl⟩ := mem_conditionalLaw.mp ha
    have hp := (hL d.1).2 b hb
    refine ⟨mul_nonneg (hS.1 d hd) (by exact_mod_cast (hL d.1).1.1 b hb),hp.2.2,?_⟩
    intro e he
    obtain ⟨arc,harc,rfl⟩ := mem_image.mp (hp.2.1.1 he)
    exact (positiveArc G arc (hp.1.1 arc harc)).1
  · obtain ⟨hc,hp⟩ := hmean states hS
    constructor <;> rw [show w = conditionalLaw states L (fun o => o.2) from rfl, expect_conditionalLaw]
    · exact hc
    · exact hp

lemma exists_small_regime_purchase (G : Graph) (K : ℚ) (g : Guide G) (hx : G.context K (realPoint g))
    (hs : G.slack (realPoint g) / G.z (realPoint g) < gamma K) (hδ : G.delta (realPoint g) < gamma K) :
    ∃ H, G.purchase H ∧ (G.price H : ℝ) < (1301/1000)*G.z (realPoint g) := by
  classical
  let x := realPoint g
  obtain ⟨R,hR,_,hPath,_,_,hz,hslack,hLift⟩ := exists_path_reduction G K x hx hs hδ
  let N := G.promote R
  let g₀ : Guide G := fun e => if e ∈ R then 1 else g e
  let g' : Guide N := g₀
  have hy : realPoint g' = G.extend R x := by
    funext e
    change E G at e
    rw [extend_value G R x e]
    have hcast : realPoint g' e = (g₀ e : ℝ) := rfl
    rw [hcast]
    dsimp only [g₀]
    by_cases h : e ∈ R
    · simp only [ite_eq_left h,Rat.cast_one]
    · simp only [ite_eq_right h]
      rfl
  have hx' : N.pathContext K (realPoint g') := hy.symm ▸ hPath
  obtain ⟨w,hw,h1,hc,hp⟩ := exists_path_branch_distribution N K g' hx'
  obtain ⟨H,hH,hcH,hratio,hprice⟩ := path_branch N K (realPoint g') hx' w ⟨hw,h1⟩ hc hp
  have hz0 : 0 < G.z x := by
    obtain ⟨_,_,_,_,_,hk,hm,hmz,_,_,_⟩ := degree_accounting G K x hx
    exact (Nat.cast_pos.mpr (by omega : 0 < G.k)).trans_le (hm.trans hmz)
  have hprice' := hprice (G.z x) hz0 (hy.symm ▸ hz)
  obtain ⟨a,ha,haP⟩ := exists_le_expect w (fun a ha => (hw a ha).1) h1 (fun A => N.price (H A))
  obtain ⟨hbuy,hLiftPrice⟩ := hLift (H a.1) (hH a ha).2
  exact ⟨H a.1 ∩ G.links,hbuy,(by exact_mod_cast hLiftPrice :
    (G.price (H a.1 ∩ G.links):ℝ) ≤ N.price (H a.1)).trans_lt (haP.trans_lt hprice')⟩

end BoundedWeights
