module

public import Solution.Flow.FaceVertices
public import Solution.Optimization.RootedLP
public import Solution.Optimization.LPAppend
public import Solution.Optimization.LPProduct
public import Solution.Optimization.TwoTermEquation

/-! Expose the tight face as a polynomial-sized LP on two flow blocks. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def RootedPurchaseNetwork.cutSystem (N : RootedPurchaseNetwork) : Flow.RootedCuts (Fin N.n) (Fin N.m) :=
  ⟨N.tail,N.head,N.root,N.demand⟩

lemma RootedPurchaseNetwork.feasible_unit_iff (N : RootedPurchaseNetwork) (hEnabled : ∀ a, N.enabled a = true)
    (x : Fin N.m → ℚ) : N.feasible x ↔ N.cutSystem.scaledFeasible 1 x := by
  rw [N.cutSystem.scaledFeasible_iff]
  simp only [RootedPurchaseNetwork.feasible,RootedPurchaseNetwork.cutSystem,hEnabled,ite_true,zero_le_one,true_and,mul_one]

@[expose] def faceFirst (N : RootedPurchaseNetwork) (a : Fin N.m) : Fin (N.lp.1.length+N.lp.1.length) :=
  ⟨a.val,a.isLt.trans_le (N.capacityColumns_le.trans (Nat.le_add_right _ _))⟩

@[expose] def faceSecond (N : RootedPurchaseNetwork) (a : Fin N.m) : Fin (N.lp.1.length+N.lp.1.length) :=
  ⟨N.lp.1.length+a.val,Nat.add_lt_add_left (a.isLt.trans_le N.capacityColumns_le) _⟩

private lemma faceSlots_ne (N : RootedPurchaseNetwork) (a : Fin N.m) : faceFirst N a ≠ faceSecond N a := by
  have h := a.isLt.trans_le N.capacityColumns_le
  intro he
  have he' := congrArg Fin.val he
  change a.val = N.lp.1.length+a.val at he'
  omega

@[expose] def RootedPurchaseNetwork.faceRows (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) :
    List (ℚ × List ℚ) := (List.finRange N.m).flatMap fun a => twoTermEquation (faceFirst N a) (faceSecond N a) t (w-t) (p a)

@[expose] def RootedPurchaseNetwork.faceLP (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) : RationalLP :=
  (N.lp.product N.lp).appendRows (N.faceRows p w t)

lemma RootedPurchaseNetwork.faceLP_columns (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) :
    (N.faceLP p w t).1.length = N.lp.1.length+N.lp.1.length := List.length_append

lemma RootedPurchaseNetwork.faceLP_rectangular (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) :
    ∀ row ∈ (N.faceLP p w t).2, row.2.length = (N.faceLP p w t).1.length := by
  refine (N.lp.product N.lp).appendRows_rectangular _ (N.lp.product_rectangular N.lp N.lp_rectangular N.lp_rectangular) ?_
  intro row hr
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
  simpa only [RationalLP.product,List.length_append] using twoTermEquation_rectangular (faceFirst N a) (faceSecond N a) t (w-t) (p a) row ha

lemma RootedPurchaseNetwork.faceLP_bounded (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) :
    (N.faceLP p w t).bounded :=
  (N.lp.product N.lp).appendRows_bounded _ (N.lp.product_bounded N.lp N.lp_rectangular N.lp_rectangular N.lp_bounded N.lp_bounded)

private lemma faceLP_extra (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ) (z : List ℚ)
    (hz : z.length = N.lp.1.length+N.lp.1.length) :
    (∀ r ∈ N.faceRows p w t, r.1 ≤ lpDot r.2 z) ↔
      ∀ a : Fin N.m, t*z[a.val]?.getD 0 + (w-t)*z[N.lp.1.length+a.val]?.getD 0 = p a := by
  constructor
  · intro h a
    have ha : ∀ r ∈ twoTermEquation (faceFirst N a) (faceSecond N a) t (w-t) (p a), r.1 ≤ lpDot r.2 z :=
      fun r hr => h r (List.mem_flatMap.mpr ⟨a,List.mem_finRange a,hr⟩)
    exact (twoTermEquation_holds_iff _ _ (faceSlots_ne N a) t (w-t) (p a) z hz).mp ha
  · intro h r hr
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
    exact (twoTermEquation_holds_iff _ _ (faceSlots_ne N a) t (w-t) (p a) z hz).mpr (h a) r ha

lemma RootedPurchaseNetwork.faceLP_lifts (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ)
    (y z : Fin N.m → ℚ) (hy : N.feasible y) (hz : N.feasible z) (hc : ∀ a, t*y a + (w-t)*z a = p a) :
    ∃ point, (N.faceLP p w t).feasible point ∧ (∀ a : Fin N.m, point[a.val]?.getD 0 = y a) := by
  obtain ⟨Y,hY,hYa⟩ := (N.lp_feasible_iff y).mp hy
  obtain ⟨Z,hZ,hZa⟩ := (N.lp_feasible_iff z).mp hz
  have hProd := (N.lp.product_feasible_append N.lp N.lp_rectangular N.lp_rectangular Y Z hY.1 hZ.1).mpr ⟨hY,hZ⟩
  have hLen : (Y ++ Z).length = N.lp.1.length+N.lp.1.length := by simp only [List.length_append,hY.1,hZ.1]
  have hs (a : Fin N.m) : (Y ++ Z)[a.val]?.getD 0 = y a := by
    have hi := a.isLt.trans_le N.capacityColumns_le
    rw [List.getElem?_append_left (by simpa only [hY.1] using hi),hYa]
  refine ⟨Y ++ Z,((N.lp.product N.lp).appendRows_feasible _ _).mpr ⟨hProd,(faceLP_extra N p w t _ hLen).mpr ?_⟩,hs⟩
  intro a
  rw [hs,List.getElem?_append_right (by rw [hY.1]; omega),hY.1,Nat.add_sub_cancel_left,hZa]
  exact hc a

lemma RootedPurchaseNetwork.faceLP_projects (N : RootedPurchaseNetwork) (p : Fin N.m → ℚ) (w t : ℚ)
    (point : List ℚ) (hPoint : (N.faceLP p w t).feasible point) :
    ∃ y z : Fin N.m → ℚ, N.feasible y ∧ N.feasible z ∧
      (∀ a, point[a.val]?.getD 0 = y a) ∧ (∀ a, t*y a + (w-t)*z a = p a) := by
  obtain ⟨hProd,hRows⟩ := ((N.lp.product N.lp).appendRows_feasible _ point).mp hPoint
  obtain ⟨Y,Z,rfl,hY,hZ⟩ := N.lp.product_split N.lp N.lp_rectangular N.lp_rectangular point hProd
  let y (a : Fin N.m) := Y[a.val]?.getD 0
  let z (a : Fin N.m) := Z[a.val]?.getD 0
  have hLen : (Y ++ Z).length = N.lp.1.length+N.lp.1.length := by simp only [List.length_append,hY.1,hZ.1]
  have hs (a : Fin N.m) : (Y ++ Z)[a.val]?.getD 0 = y a := by
    have hi := a.isLt.trans_le N.capacityColumns_le
    rw [List.getElem?_append_left (by simpa only [hY.1] using hi)]
  refine ⟨y,z,(N.lp_feasible_iff y).mpr ⟨Y,hY,fun _ => rfl⟩,(N.lp_feasible_iff z).mpr ⟨Z,hZ,fun _ => rfl⟩,hs,?_⟩
  intro a
  have h := (faceLP_extra N p w t _ hLen).mp hRows a
  rw [hs,List.getElem?_append_right (by rw [hY.1]; omega),hY.1,Nat.add_sub_cancel_left] at h
  exact h

end BoundedWeights
