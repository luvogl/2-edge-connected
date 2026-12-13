module

public import Solution.Rounding.DiamondRows
import Solution.Graph.RobustConnectivity
import Solution.Graph.Connectivity
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! Installed labels and labels forced by tight ordinary cuts are fixed
coordinates. The remaining coordinates contain a simplex of integral
purchases. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def fixedEdges : Edges G :=
  G.free ∪ (univ.filter fun e => ¬ G.feasible (univ.erase e))

lemma mem_fixedEdges (e : E G) :
    e ∈ G.fixedEdges ↔ e ∈ G.free ∨ ¬ G.feasible (univ.erase e) := by
  simp only [fixedEdges,mem_union,mem_filter,mem_univ,true_and]

lemma cut_mass_card {x : Point G} (hx : G.boxed x) (A : Edges G) :
    G.mass x A ≤ (A.card : ℝ) := by
  unfold mass
  calc
    _ ≤ ∑ _ ∈ A, (1 : ℝ) := sum_le_sum fun e _ => (hx.1 e).2
    _ = _ := by simp

lemma fixed_eq_one {x : Point G} (hx : G.ordinary x) (hf : G.feasible univ)
    {e : E G} (he : e ∈ G.fixedEdges) : x e = 1 := by
  rcases (G.mem_fixedEdges e).mp he with he | he
  · exact hx.2 e he
  · unfold feasible at he
    push Not at he
    obtain ⟨S,hS,hBad⟩ := he
    have hMass := hx.1.2 S hS
    have hFull := hf S hS
    have hCut : G.cut (univ.erase e) S = (G.cut univ S).erase e := G.cut_erase _ _ _
    rw [hCut] at hBad
    have hIn : e ∈ G.cut univ S := by
      by_contra hOut
      rw [erase_eq_of_notMem hOut] at hBad
      omega
    have hc : ((G.cut univ S).erase e).card = 1 := by
      have h := card_erase_add_one hIn
      omega
    have hs : G.mass x (G.cut univ S) = G.mass x ((G.cut univ S).erase e) + x e :=
      (sum_erase_add _ _ hIn).symm
    have hu := G.cut_mass_card hx.1 ((G.cut univ S).erase e)
    rw [hc,Nat.cast_one] at hu
    exact le_antisymm (hx.1.1 e).2 (by linarith only [hMass,hs,hu])

def removed (e : Option (E G)) : Edges G :=
  e.elim univ (fun f => if f ∈ G.fixedEdges then univ else univ.erase f)

lemma removed_integral (hf : G.feasible univ) (e : Option (E G)) :
    G.integral (G.removed e) := by
  cases e with
  | none => exact ⟨hf,subset_univ _⟩
  | some e =>
    change G.integral (if e ∈ G.fixedEdges then univ else univ.erase e)
    split
    · exact ⟨hf,subset_univ _⟩
    · rename_i h
      rw [G.mem_fixedEdges,not_or,not_not] at h
      exact ⟨h.2,fun f hf => mem_erase.mpr ⟨fun hEq => h.1 (hEq ▸ hf),mem_univ _⟩⟩

lemma diamond_convex (assembly : Machine) : Convex ℝ {x | G.diamond assembly x} := by
  intro x hx y hy a b ha hb hab
  have hb' : b ≤ 1 := by linarith only [ha,hab]
  have h : a • x + b • y = G.mix b x y := by
    funext e
    change a*x e+b*y e = (1-b)*x e+b*y e
    rw [show a = 1-b by linarith only [hab]]
  rw [h]
  exact G.diamond_mix assembly hb hb' hx hy

lemma diamond_of_missing_sum (assembly : Machine) (ha : assembles assembly qGrid largeL)
    (hn : 1 ≤ G.n) (hN : G.normal) (hf : G.feasible univ) {x : Point G}
    (hx : ∀ e,x e ≤ 1) (hFix : ∀ e ∈ G.fixedEdges,x e = 1)
    (hSum : ∑ e, (1-x e) ≤ 1) : G.diamond assembly x := by
  let w : Option (E G) → ℝ := fun e => e.elim (1-∑ f, (1-x f)) (fun f => 1-x f)
  let p : Option (E G) → Point G := fun e => G.incidence (G.removed e)
  have hw (e : Option (E G)) : 0 ≤ w e := by
    cases e with
    | none => exact sub_nonneg.mpr hSum
    | some e => exact sub_nonneg.mpr (hx e)
  have hwSum : ∑ e, w e = 1 := by rw [Fintype.sum_option]; dsimp only [w,Option.elim_none,Option.elim_some]; ring
  have hp (e : Option (E G)) : p e ∈ {y | G.diamond assembly y} :=
    (relaxation_valid assembly ha G hn hN hf).1 _ (G.removed_integral hf e)
  have hs := (G.diamond_convex assembly).sum_mem (t := (univ : Finset (Option (E G))))
    (fun e _ => hw e) hwSum (fun e _ => hp e)
  have hEq : (∑ e,w e • p e) = x := by
    funext f
    rw [Finset.sum_apply,Fintype.sum_option]
    have h0 : (w none • p none) f = 1-∑ e, (1-x e) := by simp [w,p,removed,incidence,Pi.smul_apply,smul_eq_mul]
    rw [h0]
    by_cases h : f ∈ G.fixedEdges
    · have h1 (e : E G) : (w (some e) • p (some e)) f = (1-x e) := by
        by_cases he : e ∈ G.fixedEdges
        · simp [w,p,removed,incidence,he,Pi.smul_apply,smul_eq_mul]
        · have hf' : f ≠ e := fun hEq => he (hEq ▸ h)
          simp [w,p,removed,incidence,he,hf',Pi.smul_apply,smul_eq_mul]
      simp only [h1,hFix f h,sub_add_cancel]
    · have h1 (e : E G) : (w (some e) • p (some e)) f = (1-x e) - if e = f then (1-x f) else 0 := by
        by_cases he : e = f
        · subst e; simp [w,p,removed,incidence,h,Pi.smul_apply,smul_eq_mul]
        · by_cases hf' : e ∈ G.fixedEdges
          · simp [w,p,removed,incidence,he,hf',Pi.smul_apply,smul_eq_mul]
          · simp [w,p,removed,incidence,he,hf',Ne.symm he,Pi.smul_apply,smul_eq_mul]
      simp only [h1,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
      ring
  exact hEq ▸ hs

lemma paid_mass_ge_one {x : Point G} (hx : G.ordinary x) (hFree : ¬ G.feasible G.free) :
    1 ≤ G.mass x G.links := by
  unfold feasible at hFree
  push Not at hFree
  obtain ⟨S,hS,hBad⟩ := hFree
  have hMass := hx.1.2 S hS
  have hPart : G.cut univ S \ G.cut G.free S ⊆ G.links := by
    intro e he
    obtain ⟨he,hNot⟩ := mem_sdiff.mp he
    have hCross := (G.mem_cut_iff _ _ _).mp he
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hNot ((G.mem_cut_iff _ _ _).mpr ⟨h,hCross.2⟩)⟩
  have hFree : G.cut G.free S ⊆ G.cut univ S := G.cut_mono (subset_univ _) _
  have hSplit : G.mass x (G.cut univ S) =
      G.mass x (G.cut univ S \ G.cut G.free S) + G.mass x (G.cut G.free S) :=
    (sum_sdiff hFree).symm
  have hU := G.cut_mass_card hx.1 (G.cut G.free S)
  have hCard : ((G.cut G.free S).card : ℝ) ≤ 1 := by exact_mod_cast (show (G.cut G.free S).card ≤ 1 by omega)
  have hLe : G.mass x (G.cut univ S \ G.cut G.free S) ≤ G.mass x G.links :=
    sum_le_sum_of_subset_of_nonneg hPart (fun e _ _ => (hx.1.1 e).1)
  linarith only [hMass,hSplit,hU,hCard,hLe]

lemma z_lower_of_paid {x : Point G} (hx : G.ordinary x) (hFree : ¬ G.feasible G.free)
    {r : ℝ} (hr : 0 ≤ r) (hPrice : ∀ e ∈ G.links,r ≤ (G.c e : ℝ)) :
    r ≤ G.z x := by
  have hMass := G.paid_mass_ge_one hx hFree
  rw [z_eq_dot]
  calc
    r = r*1 := by ring
    _ ≤ r*G.mass x G.links := mul_le_mul_of_nonneg_left hMass hr
    _ ≤ ∑ e ∈ G.links, (G.c e : ℝ)*x e := by
      rw [mass,Finset.mul_sum]
      exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hPrice e he) (hx.1.1 e).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ =>
      mul_nonneg (Rat.cast_nonneg.mpr (G.nonneg e)) (hx.1.1 e).1)

end WeightedECSS.Graph
