module

public import Solution.Ascending.NearMSTContext
public import Solution.Machines.Framing
import Solution.Ascending.FinalRepair
import Solution.Terminal.Histories
import Solution.Graph.CutSums
import Solution.Parameters
import Mathlib.Tactic

/-! A connected free forest admits a direct repair, and individual
terminal demands follow from the ordinary rows. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

theorem Graph.odd_of_terminal_violation (G : Graph) {d : Guide G} {p : Grid} {T : Terminal G}
    {x : Point G} (hx : G.ordinary x) (hT : G.hist d p T) {w : Word} (h : G.violates T x w) :
    ∃ u, w = true :: u ∧ G.oddViolation T x u := by
  rcases h with ⟨v,hv,hBad,_⟩ | h
  · exfalso
    apply hBad
    obtain ⟨y,t,i,C,hR,hL,hCert⟩ := hT
    let a : Climb G := ⟨d,p,y⟩
    obtain ⟨rows,hr,he⟩ := a.terminalAt_certified hR hL hCert v hv
    have hRow (r : OrdinaryRow G) (h : G.allowed r) : 0 ≤ G.rowSlack x r := by
      cases r with
      | lower e => exact (hx.1.1 e).1
      | upper e => exact sub_nonneg.mpr (hx.1.1 e).2
      | installed e => exact sub_nonneg.mpr (hx.2 e h).ge
      | cut S => exact sub_nonneg.mpr (hx.1.2 S h)
    have hm : 0 ≤ (rows.map (G.rowSlack x)).sum := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨r,hR,rfl⟩ := List.mem_map.mp hz
      exact hRow r (hr r hR)
    have he := he x
    change 0 ≤ G.demandSlack T v x
    norm_num at he
    linarith only [hm,he]
  · exact h

theorem connected_free_purchase : ∃ M : Machine, ∀ (G : Graph) (g d : Guide G),
    let x := realPoint g
    G.context x → G.admissible d → G.k ≤ 1 →
    ∃ H, M.runs (frameWord (graphWord G) (frameWord (guideWord d) (frameWord (setWord G.free) (setWord G.links))))
        (setWord H) ∧ G.feasible H ∧
      (G.cost d H : ℝ) ≤ (2-(gain : ℝ))*G.dot d x + (cStar : ℝ)*(G.dot d x-G.mst d) := by
  obtain ⟨M,hM⟩ := Graph.reserve_repair
  refine ⟨M,fun G g d hc hd hk => ?_⟩
  let x := realPoint g
  have hg (e : E G) : 0 ≤ g e := Rat.cast_nonneg.mp ((hc.2.2.2.1.1.1 e).1)
  have hConn := G.free_joined_of_k_le_one hk
  have hρ := Rat.cast_pos (K := ℝ).mpr rho_pos
  have hDis : Disjoint G.free G.links := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hCut (S : Shore G) (f : E G) (hf : G.cut G.free S = {f}) : rho ≤ ∑ e ∈ G.cut G.links S, g e := by
    have hsep := (G.mem_cut_iff _ _ _).mp (hf ▸ mem_singleton_self f) |>.2
    have hp : G.proper S := by
      by_cases h : (G.ends f).1 ∈ S
      · have hn : (G.ends f).2 ∉ S := fun h₂ => hsep (iff_of_true h h₂)
        exact ⟨⟨_,h⟩,fun h => hn (h.symm ▸ mem_univ _)⟩
      · have h₂ : (G.ends f).2 ∈ S := by by_contra hn; exact hsep (iff_of_false h hn)
        exact ⟨⟨_,h₂⟩,fun h₀ => h (h₀.symm ▸ mem_univ _)⟩
    have he : (univ : Edges G) = G.free ∪ G.links := by ext e; simp [links]
    have hsum : G.mass x (G.cut univ S) = G.mass x (G.cut G.free S) + G.mass x (G.cut G.links S) := by
      nth_rw 1 [he]
      rw [G.cut_union]
      apply sum_union
      exact hDis.mono (filter_subset _ _) (filter_subset _ _)
    have hMass := hc.2.2.2.1.1.2 S hp
    change 2 ≤ G.mass x (G.cut univ S) at hMass
    rw [hsum,hf,show G.mass x {f} = x f from sum_singleton _ _] at hMass
    have hOne := (hc.2.2.2.1.1.1 f).2
    have hR : (rho : ℝ) ≤ 1 := by exact_mod_cast rho_le_one
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_sum]
    change (rho : ℝ) ≤ G.mass x (G.cut G.links S)
    linarith only [hR,hOne,hMass]
  obtain ⟨H,hRun,hH,_,hCost⟩ := hM G d g G.free G.links (by have := hc.1; omega)
    (G.admissible_nonneg hd) hg hConn hDis hCut
  refine ⟨H,hRun,hH,?_⟩
  have hZero : G.cost d G.free = 0 := sum_eq_zero hd.1
  have hSum : (∑ e ∈ G.links,(d e : ℝ)*x e) = G.dot d x := by
    apply sum_subset (subset_univ _)
    intro e _ he
    have he' : e ∈ G.free := by
      by_contra h
      exact he (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    rw [hd.1 e he',Rat.cast_zero,zero_mul]
  have h := Rat.cast_le (K := ℝ).mpr hCost
  simp only [hZero,zero_add,Rat.cast_add,Rat.cast_zero,Rat.cast_div,Rat.cast_mul,Rat.cast_sum,Rat.cast_ofNat] at h
  change (G.cost d H : ℝ) ≤ 2*(∑ e ∈ G.links,(d e : ℝ)*x e)/(rho : ℝ) at h
  rw [hSum] at h
  rw [G.mst_eq_zero_of_free_spanning hd hc.2.1 hk,sub_zero]
  have hz := G.dot_nonneg (G.admissible_nonneg hd) (fun e => (hc.2.2.2.1.1.1 e).1)
  have hC : (2 : ℝ)/(rho : ℝ) ≤ cStar := by
    rw [cStar,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by norm_num) hρ.le
  have hh : 2*G.dot d x/(rho : ℝ) ≤ (cStar : ℝ)*G.dot d x := by
    calc
      _ = (2/(rho : ℝ))*G.dot d x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hz
  have hNon : 0 ≤ (2-(gain : ℝ))*G.dot d x := mul_nonneg (by norm_num [gain]) hz
  linarith only [h,hh,hNon]

end WeightedECSS
