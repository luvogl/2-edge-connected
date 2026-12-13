module

public import Solution.Frontier.CanonicalQuotient
public import Solution.Frontier.RestrictedCut
import Solution.Machines.MaskSlices
import Solution.Frontier.VirtualCuts
import Solution.Machines.Determinism
import Mathlib.Tactic

/-! Test a state purchase by assigning capacity one to its labels and
adding the virtual edge between the two inside endpoints. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

structure StateCheck where
  a : FrontierInput
  H : Edges a.G

namespace StateCheck
variable (x : StateCheck)

@[reducible, expose] def input : Word := frameWord x.a.parsed (setWord x.H)

@[expose] def virtualEnds : V x.a.G × V x.a.G :=
  match x.a.canonicalExits with
  | .empty _ => (⟨0,x.a.hN⟩,⟨0,x.a.hN⟩)
  | .pair e f _ _ _ _ => (insideEnd x.a.G x.a.C e,insideEnd x.a.G x.a.C f)

@[reducible, expose] def augmented : Graph where
  n := x.a.G.n
  m := x.a.G.m+1
  ends := Fin.lastCases x.virtualEnds x.a.G.ends
  c := Fin.lastCases 1 (fun e => if e ∈ x.H then 1 else 0)
  nonneg i := Fin.lastCases (by norm_num) (fun e => by by_cases h : e ∈ x.H <;>
    simp [Fin.lastCases_castSucc,h]) i

@[expose] def good : Prop := x.a.G.statePurchase x.a.C x.a.X x.H

private lemma virtual_delta (S : Shore x.a.G) (hS : S ⊆ x.a.C) :
    (if ¬ (x.virtualEnds.1 ∈ S ↔ x.virtualEnds.2 ∈ S) then (1 : ℚ) else 0) =
      x.a.G.virtualCross x.a.X S := by
  cases hX : x.a.canonicalExits with
  | empty he => simp [virtualEnds,hX,he,virtualCross_empty]
  | pair e f hn he hE hF =>
    unfold virtualEnds
    rw [hX]
    change (if ¬ (insideEnd x.a.G x.a.C e ∈ S ↔ insideEnd x.a.G x.a.C f ∈ S) then (1 : ℚ) else 0) = _
    rw [he,virtualCross_pair hn hE hF hS]
    split <;> rfl

lemma augmented_cut (S : Shore x.a.G) (hS : S ⊆ x.a.C)
    (hH : x.H ⊆ x.a.G.internal univ x.a.C) :
    x.augmented.price (linksBetween x.augmented S (x.a.C \ S)) =
      (x.a.G.cut x.H S).card + x.a.G.virtualCross x.a.X S := by
  change (∑ e ∈ linksBetween x.augmented S (x.a.C \ S),x.augmented.c e) = _
  have hSum := sum_filter (s := (univ : Edges x.augmented))
    (fun e => e ∈ linksBetween x.augmented S (x.a.C \ S)) x.augmented.c
  have hSet : (univ : Edges x.augmented).filter (fun e => e ∈ linksBetween x.augmented S (x.a.C \ S)) =
      linksBetween x.augmented S (x.a.C \ S) := by ext e; simp
  rw [hSet] at hSum
  rw [hSum]
  change (∑ e : Fin (x.a.G.m+1),
    if e ∈ linksBetween x.augmented S (x.a.C \ S) then x.augmented.c e else 0) = _
  rw [Fin.sum_univ_add]
  rw [Fin.sum_univ_one]
  change ((∑ e : E x.a.G,
      if e.castSucc ∈ linksBetween x.augmented S (x.a.C \ S) then
        x.augmented.c e.castSucc else 0) +
      (if Fin.last x.a.G.m ∈ linksBetween x.augmented S (x.a.C \ S) then x.augmented.c (Fin.last x.a.G.m) else 0)) = _
  simp only [augmented,Fin.lastCases_castSucc,Fin.lastCases_last]
  have hPhys : (∑ e : E x.a.G,
      if e.castSucc ∈ linksBetween x.augmented S (x.a.C \ S) then
        (if e ∈ x.H then (1 : ℚ) else 0) else 0) = (x.a.G.cut x.H S).card := by
    have hCard : ((x.a.G.cut x.H S).card : ℚ) =
        ∑ e : E x.a.G, if e ∈ x.a.G.cut x.H S then (1 : ℚ) else 0 := by
      have hEq : (univ : Edges x.a.G).filter (fun e => e ∈ x.a.G.cut x.H S) = x.a.G.cut x.H S := by
        ext e
        simp
      rw [← sum_filter,hEq,sum_const,nsmul_eq_mul,mul_one]
    rw [hCard]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ x.H
    · have hC := (mem_filter.mp (hH he)).2
      have hEq : e.castSucc ∈ linksBetween x.augmented S (x.a.C \ S) ↔ e ∈ x.a.G.cut x.H S := by
        rw [mem_linksBetween (G := x.augmented),Graph.mem_cut_iff]
        have hEnds : x.augmented.ends e.castSucc = x.a.G.ends e := by
          simp only [augmented,Fin.lastCases_castSucc]
        rw [hEnds]
        simp only [mem_sdiff,hC.1,hC.2,true_and,he]
        tauto
      simp only [he,ite_true]
      by_cases h : e ∈ x.a.G.cut x.H S <;> simp [h,(hEq.mpr),(hEq.not.mpr)]
    · simp [he,Graph.mem_cut_iff]
  have hV : (if Fin.last x.a.G.m ∈ linksBetween x.augmented S (x.a.C \ S) then (1 : ℚ) else 0) =
      x.a.G.virtualCross x.a.X S := by
    rw [← x.virtual_delta S hS]
    have hEnds : x.virtualEnds.1 ∈ x.a.C ∧ x.virtualEnds.2 ∈ x.a.C ∨ x.virtualEnds.1 = x.virtualEnds.2 := by
      cases hX : x.a.canonicalExits with
      | empty he => exact Or.inr (by simp [virtualEnds,hX])
      | pair e f hn he hE hF => exact Or.inl (by simp only [virtualEnds,hX]; exact ⟨(exit_ends hE).1,(exit_ends hF).1⟩)
    have hEq : Fin.last x.a.G.m ∈ linksBetween x.augmented S (x.a.C \ S) ↔
        ¬ (x.virtualEnds.1 ∈ S ↔ x.virtualEnds.2 ∈ S) := by
      rw [mem_linksBetween (G := x.augmented)]
      have hEdge : x.augmented.ends (Fin.last x.a.G.m) = x.virtualEnds := by
        simp only [augmented,Fin.lastCases_last]
      rw [hEdge]
      simp only [mem_sdiff]
      rcases hEnds with ⟨h1,h2⟩ | he
      · simp [h1,h2]
        tauto
      · rw [he]
        tauto
    by_cases h : Fin.last x.a.G.m ∈ linksBetween x.augmented S (x.a.C \ S)
    · rw [if_pos h,if_pos (hEq.mp h)]
    · rw [if_neg h,if_neg (hEq.not.mp h)]
  rw [hPhys,hV,add_comm]

lemma purchase_iff :
    x.good ↔ x.H ⊆ x.a.G.internal univ x.a.C ∧
      ∀ S ⊂ x.a.C, S.Nonempty → 2 ≤ x.augmented.price (linksBetween x.augmented S (x.a.C \ S)) := by
  refine ⟨?_,?_⟩
  · intro h
    exact ⟨h.1,fun S hS hn => by rw [x.augmented_cut S hS.le h.1]; exact_mod_cast (h.2 S hS hn).2⟩
  · rintro ⟨hH,h⟩
    refine ⟨hH,fun S hS hn => ?_⟩
    have hh := h S hS hn
    rw [x.augmented_cut S hS.le hH] at hh
    have hLe : 2 ≤ (x.a.G.cut x.H S).card + x.a.G.virtualCross x.a.X S := by exact_mod_cast hh
    have hV := virtualCross_le_one x.a.G x.a.X S
    exact ⟨by omega,hLe⟩

end StateCheck
end WeightedECSS.Assembly
