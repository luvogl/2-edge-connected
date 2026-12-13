module

public import Solution.Frontier.Subdivision
public import Solution.Frontier.DeficientShoreBounds
import Mathlib.Tactic

/-! Lift a physical cut through the subdivision. A surviving middle vertex
stays beside an incident surviving endpoint. A deleted middle vertex
removes exactly the capacity of its physical label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

inductive Side
  | left | right | omitted
  deriving DecidableEq

variable (G : Graph) (J : Edges G)

@[expose] def physicalSide (S T : Shore G) (v : V G) : Side :=
  if v ∈ S then .left else if v ∈ T then .right else .omitted

@[expose] def subdividedSide (color : V G → Side) (skip : Option (E G)) : V (subdivided G J) → Side :=
  Fin.addCases color (fun i =>
    let e := J.orderEmbOfFin rfl i
    if skip = some e then .omitted
    else if color (G.ends e).1 = .omitted then color (G.ends e).2 else color (G.ends e).1)

@[simp] lemma subdividedSide_original (color : V G → Side) (skip : Option (E G)) (v : V G) :
    subdividedSide G J color skip (originalVertex G J v) = color v := by rw [subdividedSide,originalVertex,Fin.addCases_left]

@[simp] lemma subdividedSide_middle (color : V G → Side) (skip : Option (E G)) {e : E G} (he : e ∈ J) :
    subdividedSide G J color skip (middleVertex G J e he) =
      if skip = some e then .omitted else if color (G.ends e).1 = .omitted then color (G.ends e).2 else color (G.ends e).1 := by
  rw [subdividedSide,middleVertex,Fin.addCases_right]
  have heq : J.orderEmbOfFin rfl ((J.orderIsoOfFin rfl).symm ⟨e,he⟩) = e := by
    change ((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm ⟨e,he⟩)).val = e
    rw [OrderIso.apply_symm_apply]
  rw [heq]

@[expose] def coloredShore (C : V G → Side) (k : Side) : Shore G := univ.filter (fun v => C v = k)

@[simp] lemma mem_coloredShore (C : V G → Side) (k : Side) (v : V G) :
    v ∈ coloredShore G C k ↔ C v = k := by simp [coloredShore]

lemma physicalSide_left (S T : Shore G) : coloredShore G (physicalSide G S T) .left = S := by
  ext v
  by_cases h : v ∈ S <;> by_cases ht : v ∈ T <;> simp [physicalSide,h,ht]

lemma physicalSide_right (S T : Shore G) (h : Disjoint S T) : coloredShore G (physicalSide G S T) .right = T := by
  ext v
  by_cases hv : v ∈ S
  · have hn : v ∉ T := fun ht => disjoint_left.mp h hv ht
    simp [physicalSide,hv,hn]
  · by_cases ht : v ∈ T <;> simp [physicalSide,hv,ht]

@[expose] def crossesSides (a b : Side) : Prop := (a = .left ∧ b = .right) ∨ (a = .right ∧ b = .left)

lemma colored_between (u : Point G) (color : V G → Side) : crossingMass G u
    (coloredShore G color .left) (coloredShore G color .right) = ∑ e,
      if crossesSides (color (G.ends e).1) (color (G.ends e).2) then u e else 0 := by
  change (∑ e ∈ linksBetween G _ _,u e) = _
  rw [linksBetween,sum_filter]
  apply sum_congr rfl
  intro e _
  have h : ((G.ends e).1 ∈ coloredShore G color .left ∧ (G.ends e).2 ∈ coloredShore G color .right ∨
      (G.ends e).2 ∈ coloredShore G color .left ∧ (G.ends e).1 ∈ coloredShore G color .right) ↔
      crossesSides (color (G.ends e).1) (color (G.ends e).2) := by
    simp only [mem_coloredShore,crossesSides]
    aesop
  exact if_congr h rfl rfl

private lemma half_cross_sum (a b : Side) (weight : ℝ) :
    let mid := if a = .omitted then b else a
    ((if crossesSides a mid then weight else 0) + (if crossesSides mid b then weight else 0)) =
      (if crossesSides a b then weight else 0) := by
  cases a <;> cases b <;> simp [crossesSides]

private lemma half_cross_omitted (a b : Side) (weight : ℝ) :
    ((if crossesSides a .omitted then weight else 0) + (if crossesSides .omitted b then weight else 0)) = 0 := by
  cases a <;> cases b <;> simp [crossesSides]

lemma lifted_cross_mass (u : Point G) (color : V G → Side) (skip : Option (E G))
    (hSkip : ∀ e, skip = some e → e ∈ J) :
    crossingMass (subdivided G J) (subdividedPoint G J u)
      (coloredShore (subdivided G J) (subdividedSide G J color skip) .left)
      (coloredShore (subdivided G J) (subdividedSide G J color skip) .right) =
      ∑ e, if skip ≠ some e ∧ crossesSides (color (G.ends e).1) (color (G.ends e).2) then u e else 0 := by
  let Q := subdivided G J
  let c := subdividedSide G J color skip
  let f (a : Arc G) : ℝ :=
    if crossesSides (c (subdividedEnds G J a).1) (c (subdividedEnds G J a).2) then
      (if a.1 ∈ J ∨ a.2 = false then u a.1 else 0) else 0
  rw [colored_between]
  have hSum : (∑ i : E Q, if crossesSides (c (Q.ends i).1) (c (Q.ends i).2) then subdividedPoint G J u i else 0) = ∑ a, f a := by
    apply Fintype.sum_equiv G.bidirectedArc
    intro i
    rfl
  rw [hSum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  by_cases he : e ∈ J
  · have h₀ : subdividedEnds G J (e,false) =
        (originalVertex G J (G.ends e).1,middleVertex G J e he) := by
      unfold subdividedEnds
      change (match G.ends e with
        | (v,w) => if h : e ∈ J then
            if false = true then (middleVertex G J e h,originalVertex G J w)
            else (originalVertex G J v,middleVertex G J e h)
          else if false = true then (originalVertex G J v,originalVertex G J v)
            else (originalVertex G J v,originalVertex G J w)) = _
      obtain ⟨v,w⟩ := G.ends e
      simp only [dite_eq_left he,Bool.false_eq_true,ite_false]
    have h₁ : subdividedEnds G J (e,true) =
        (middleVertex G J e he,originalVertex G J (G.ends e).2) := by
      unfold subdividedEnds
      change (match G.ends e with
        | (v,w) => if h : e ∈ J then
            if true = true then (middleVertex G J e h,originalVertex G J w)
            else (originalVertex G J v,middleVertex G J e h)
          else if true = true then (originalVertex G J v,originalVertex G J v)
            else (originalVertex G J v,originalVertex G J w)) = _
      obtain ⟨v,w⟩ := G.ends e
      simp only [dite_eq_left he,ite_true]
    have hOrig (v : V G) : c (originalVertex G J v) = color v := subdividedSide_original G J color skip v
    have hMid : c (middleVertex G J e he) =
        if skip = some e then .omitted else if color (G.ends e).1 = .omitted then color (G.ends e).2 else color (G.ends e).1 :=
      subdividedSide_middle G J color skip he
    simp only [f,h₀,h₁,hOrig,hMid,he,true_or,ite_true]
    by_cases hO : skip = some e
    · simp only [hO,ite_true,ne_eq,not_true_eq_false,false_and,ite_false]
      first | exact half_cross_omitted _ _ _ | rw [add_comm]; exact half_cross_omitted _ _ _
    · simp only [hO,ne_eq,not_false_eq_true,true_and]
      first | exact half_cross_sum _ _ _ | rw [add_comm]; exact half_cross_sum _ _ _
  · have hO : skip ≠ some e := fun h => he (hSkip e h)
    simp [f,c,subdividedEnds,he,hO]

lemma no_physical_mass_shift (u : Point G) (S T : Shore G) (hST : Disjoint S T) :
    crossingMass (subdivided G J) (subdividedPoint G J u)
      (coloredShore (subdivided G J) (subdividedSide G J (physicalSide G S T) none) .left)
      (coloredShore (subdivided G J) (subdividedSide G J (physicalSide G S T) none) .right) = crossingMass G u S T := by
  rw [lifted_cross_mass G J u (physicalSide G S T) none (by simp)]
  have hEq := colored_between G u (physicalSide G S T)
  rw [physicalSide_left,physicalSide_right G S T hST] at hEq
  simpa only [ne_eq,reduceCtorEq,not_false_eq_true,true_and] using hEq.symm

lemma mass_shift_except_label (u : Point G) (S T : Shore G) (hST : Disjoint S T) (e : E G) (he : e ∈ J) :
    crossingMass (subdivided G J) (subdividedPoint G J u)
      (coloredShore (subdivided G J) (subdividedSide G J (physicalSide G S T) (some e)) .left)
      (coloredShore (subdivided G J) (subdividedSide G J (physicalSide G S T) (some e)) .right) =
      G.mass u ((linksBetween G S T).erase e) := by
  rw [lifted_cross_mass G J u (physicalSide G S T) (some e) (fun f h => (Option.some.inj h) ▸ he)]
  have hKey (f : E G) : crossesSides (physicalSide G S T (G.ends f).1) (physicalSide G S T (G.ends f).2) ↔
      f ∈ linksBetween G S T := by
    rw [mem_linksBetween]
    have hleft (v : V G) : physicalSide G S T v = .left ↔ v ∈ S := by
      rw [← mem_coloredShore,physicalSide_left]
    have hright (v : V G) : physicalSide G S T v = .right ↔ v ∈ T := by
      rw [← mem_coloredShore,physicalSide_right G S T hST]
    simp only [crossesSides,hleft,hright]
    aesop
  have heq : (linksBetween G S T).erase e = (univ : Edges G).filter (fun f => some e ≠ some f ∧
      crossesSides (physicalSide G S T (G.ends f).1) (physicalSide G S T (G.ends f).2)) := by
    ext f
    simp only [mem_erase,mem_filter,mem_univ,true_and,hKey,ne_eq,Option.some.injEq,eq_comm]
  rw [mass,heq,sum_filter]

end WeightedECSS.Frontier
