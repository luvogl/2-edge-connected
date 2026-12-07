module

public import Solution.Flow.RootedFaceLP
public import Solution.Flow.PeelAmount

/-! Optimize the remaining mass after fixing the integral point to peel. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Flow

@[expose] def peelScalarLP : RationalLP := ([1],[])

@[expose] def peelFirst (N : RootedPurchaseNetwork) (a : Fin N.m) : Fin (N.lp.1.length+1) :=
  ⟨a.val,a.isLt.trans (Nat.lt_succ_of_le N.capacityColumns_le)⟩

@[expose] def peelLast (N : RootedPurchaseNetwork) : Fin (N.lp.1.length+1) := Fin.last N.lp.1.length

private lemma peelSlots_ne (N : RootedPurchaseNetwork) (a : Fin N.m) : peelFirst N a ≠ peelLast N := by
  have h := a.isLt.trans_le N.capacityColumns_le
  intro he
  exact h.ne (congrArg Fin.val he)

@[expose] def RootedPurchaseNetwork.peelRows (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) :
    List (ℚ × List ℚ) :=
  (List.finRange N.m).flatMap fun a => twoTermEquation (peelFirst N a) (peelLast N) 1 (w*y a-p a) (y a)

@[expose] def RootedPurchaseNetwork.peelLP (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) : RationalLP :=
  (N.lp.product peelScalarLP).appendRows (N.peelRows p y w)

private lemma peelScalar_rect : ∀ r ∈ peelScalarLP.2, r.2.length = peelScalarLP.1.length := by
  simp [peelScalarLP]

private lemma peelScalar_feasible (u : ℚ) : peelScalarLP.feasible [u] := by
  simp [peelScalarLP,RationalLP.feasible]

lemma RootedPurchaseNetwork.peelLP_rectangular (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) :
    ∀ row ∈ (N.peelLP p y w).2, row.2.length = (N.peelLP p y w).1.length := by
  refine (N.lp.product peelScalarLP).appendRows_rectangular _ (N.lp.product_rectangular peelScalarLP N.lp_rectangular peelScalar_rect) ?_
  intro row hr
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
  simpa only [RationalLP.product,List.length_append,peelScalarLP,List.length_singleton] using
    twoTermEquation_rectangular (peelFirst N a) (peelLast N) 1 (w*y a-p a) (y a) row ha

private lemma peelLP_extra (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ) (z : List ℚ)
    (hz : z.length = N.lp.1.length+1) :
    (∀ r ∈ N.peelRows p y w, r.1 ≤ lpDot r.2 z) ↔
      ∀ a : Fin N.m, z[a.val]?.getD 0 + (w*y a-p a)*z[N.lp.1.length]?.getD 0 = y a := by
  constructor
  · intro h a
    have ha : ∀ r ∈ twoTermEquation (peelFirst N a) (peelLast N) 1 (w*y a-p a) (y a), r.1 ≤ lpDot r.2 z :=
      fun r hr => h r (List.mem_flatMap.mpr ⟨a,List.mem_finRange a,hr⟩)
    have he := (twoTermEquation_holds_iff _ _ (peelSlots_ne N a) 1 (w*y a-p a) (y a) z hz).mp ha
    simpa only [peelFirst,peelLast,Fin.val_last,one_mul] using he
  · intro h r hr
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hr
    exact (twoTermEquation_holds_iff _ _ (peelSlots_ne N a) 1 (w*y a-p a) (y a) z hz).mpr
      (by simpa only [peelFirst,peelLast,Fin.val_last,one_mul] using h a) r ha

lemma RootedPurchaseNetwork.peelLP_lifts (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ)
    (z : Fin N.m → ℚ) (u : ℚ) (hz : N.feasible z) (hc : ∀ e, z e+(w*y e-p e)*u = y e) :
    ∃ v, (N.peelLP p y w).feasible v ∧ v[N.lp.1.length]?.getD 0 = u := by
  obtain ⟨Z,hZ,hZa⟩ := (N.lp_feasible_iff z).mp hz
  have hProd := (N.lp.product_feasible_append peelScalarLP N.lp_rectangular peelScalar_rect Z [u] hZ.1 rfl).mpr
    ⟨hZ,peelScalar_feasible u⟩
  have hLen : (Z ++ [u]).length = N.lp.1.length+1 := by simp only [List.length_append,hZ.1,List.length_singleton]
  have hu : (Z ++ [u])[N.lp.1.length]?.getD 0 = u := by
    rw [List.getElem?_append_right (by rw [hZ.1]),hZ.1,Nat.sub_self]
    rfl
  refine ⟨Z ++ [u],((N.lp.product peelScalarLP).appendRows_feasible _ _).mpr ⟨hProd,(peelLP_extra N p y w _ hLen).mpr ?_⟩,hu⟩
  intro a
  have ha := a.isLt.trans_le N.capacityColumns_le
  rw [hu,List.getElem?_append_left (by simpa only [hZ.1] using ha),hZa]
  exact hc a

lemma RootedPurchaseNetwork.peelLP_projects (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ)
    (v : List ℚ) (hv : (N.peelLP p y w).feasible v) :
    ∃ (Z : List ℚ) (z : Fin N.m → ℚ) (u : ℚ), v = Z ++ [u] ∧ N.lp.feasible Z ∧ N.feasible z ∧
      v[N.lp.1.length]?.getD 0 = u ∧ (∀ e, z e+(w*y e-p e)*u = y e) := by
  obtain ⟨hProd,hRows⟩ := ((N.lp.product peelScalarLP).appendRows_feasible _ v).mp hv
  obtain ⟨Z,U,rfl,hZ,hU⟩ := N.lp.product_split peelScalarLP N.lp_rectangular peelScalar_rect v hProd
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp hU.1
  let z (e : Fin N.m) := Z[e.val]?.getD 0
  have hLen : (Z ++ [u]).length = N.lp.1.length+1 := by simp only [List.length_append,hZ.1,List.length_singleton]
  have hu : (Z ++ [u])[N.lp.1.length]?.getD 0 = u := by
    rw [List.getElem?_append_right (by rw [hZ.1]),hZ.1,Nat.sub_self]
    rfl
  refine ⟨Z,z,u,rfl,hZ,(N.lp_feasible_iff z).mpr ⟨Z,hZ,fun _ => rfl⟩,hu,?_⟩
  intro a
  have he := (peelLP_extra N p y w _ hLen).mp hRows a
  have ha := a.isLt.trans_le N.capacityColumns_le
  rw [hu,List.getElem?_append_left (by simpa only [hZ.1] using ha)] at he
  exact he

lemma RootedPurchaseNetwork.peelLP_bounded (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ)
    (hy : N.feasible y) (hDiff : ∃ e, w*y e ≠ p e) : (N.peelLP p y w).bounded := by
  obtain ⟨a,ha⟩ := hDiff
  obtain ⟨B,hB⟩ := N.lp_bounded
  have hpos : 0 < |w*y a-p a| := abs_pos.mpr (sub_ne_zero.mpr ha)
  refine ⟨max B (1/|w*y a-p a|),fun v hv x hx => ?_⟩
  obtain ⟨Z,z,u,rfl,hZ,hz,_,hEq⟩ := N.peelLP_projects p y w v hv
  have hy₁ : y a ≤ 1 := (hy.1 a).2.trans (by split <;> norm_num)
  have hz₁ : z a ≤ 1 := (hz.1 a).2.trans (by split <;> norm_num)
  have hDiffAbs : |y a-z a| ≤ 1 := abs_le.mpr ⟨by linarith only [(hy.1 a).1,hz₁],by linarith only [(hz.1 a).1,hy₁]⟩
  have hProd : |u| * |w*y a-p a| ≤ 1 := by
    rw [← abs_mul,mul_comm,show (w*y a-p a)*u = y a-z a by linarith only [hEq a]]
    exact hDiffAbs
  rcases List.mem_append.mp hx with h | h
  · exact (hB Z hZ x h).trans (le_max_left _ _)
  · have hx : x = u := List.mem_singleton.mp h
    rw [hx]
    exact ((le_div_iff₀ hpos).mpr hProd).trans (le_max_right _ _)

lemma RootedPurchaseNetwork.peelLP_objective (N : RootedPurchaseNetwork) (p y : Fin N.m → ℚ) (w : ℚ)
    (hPrice : ∀ a, N.price a = 0) (v : List ℚ) (hV : (N.peelLP p y w).feasible v) :
    lpDot (N.peelLP p y w).1 v = v[N.lp.1.length]?.getD 0 := by
  obtain ⟨Z,z,u,rfl,hZ,_,hu,_⟩ := N.peelLP_projects p y w v hV
  rw [hu]
  change lpDot (N.lp.1 ++ [1]) (Z ++ [u]) = u
  rw [lpDot_append _ _ _ _ hZ.1.symm,N.lp_zeroObjective hPrice,lpDot_zero]
  simp [lpDot]

end BoundedWeights
