module

public import Solution.ThinSets.CoverLinearProgram
public import Solution.Optimization.MarginalLPEncoding

/-! Identify the serialized records with the mathematical marginal LP. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def columnLabel (a : ThinInput) (b : ℕ) : a.Coord b → MarginalColumn
  | .inl (v,s) => ⟨false,v.val,((a.stateOrder b).symm s).val,0⟩
  | .inr (e,s,t) => ⟨true,e.val.val,((a.stateOrder b).symm s).val,((a.stateOrder b).symm t).val⟩

@[expose] def equationLabel (a : ThinInput) (b : ℕ) : a.Equation b → MarginalEquation
  | .inl v => ⟨true,false,v.val,0,0⟩
  | .inr (.inl (e,s)) => ⟨false,false,(a.G.rootEnds a.T a.r e.val).1.val,e.val.val,((a.stateOrder b).symm s).val⟩
  | .inr (.inr (e,s)) => ⟨false,true,(a.G.rootEnds a.T a.r e.val).2.val,e.val.val,((a.stateOrder b).symm s).val⟩

abbrev marginalTableFor (a : ThinInput) (b : ℕ) (q : ℚ) : MarginalTable where
  n := a.coordCount b
  columns := a.columnLabel b ∘ a.coordOrder b
  equations := List.ofFn (a.equationLabel b ∘ a.equationOrder b)
  enabled := univ.filter fun i => (a.G.coverTree a.T a.tree.1 a.r a.U b).enabled (a.coordOrder b i)
  cost := a.G.coverCost a.reference q ∘ a.coordOrder b

private lemma coef_eq (a : ThinInput) (b : ℕ) (e : a.Equation b) (c : a.Coord b) :
    (a.equationLabel b e).coef (a.columnLabel b c) = (a.G.coverTree a.T a.tree.1 a.r a.U b).equationCoef e c := by
  rcases e with v | ⟨e,s⟩ | ⟨e,s⟩ <;> rcases c with ⟨v',t⟩ | ⟨f,t,u⟩ <;>
    simp only [equationLabel,columnLabel,MarginalEquation.coef,MarginalEquation.positive,MarginalEquation.negative,
      Bool.false_and,Bool.true_and,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_or,Bool.or_false,
      Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq,Graph.coverTree,TreeConstraints.equationCoef,
      Fin.val_inj,Subtype.val_inj,Equiv.apply_eq_iff_eq,← Bool.decide_and]
  all_goals split <;> simp_all
  all_goals
    rename_i hn
    exact (ite_eq_right (fun h => hn h.1 h.2)).symm

private lemma rhs_eq (a : ThinInput) (b : ℕ) (e : a.Equation b) :
    (a.equationLabel b e).rhs = TreeConstraints.equationRhs e := by
  rcases e with v | ⟨e,s⟩ | ⟨e,s⟩ <;> rfl

theorem marginalTableFor_lp (a : ThinInput) (b : ℕ) (q : ℚ) :
    (a.marginalTableFor b q).lp = a.coverLP b q := by
  let tree := a.G.coverTree a.T a.tree.1 a.r a.U b
  let order := a.coordOrder b
  let rows := a.equationOrder b
  have hBox (i : Fin (a.coordCount b)) :
      coordinateBoxRows (a.marginalTableFor b q).enabled i = tree.coordRows order (order i) := by
    have hm : i ∈ (a.marginalTableFor b q).enabled ↔ tree.enabled (order i) := by
      exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp only [coordinateBoxRows,TreeConstraints.coordRows,Equiv.apply_eq_iff_eq]
    by_cases h : tree.enabled (order i)
    · rw [ite_eq_left h,ite_eq_left (hm.mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun hi => h (hm.mp hi))]
  have hEq (i : Fin (a.eqCount b)) :
      (a.equationLabel b (rows i)).rows (List.ofFn (a.columnLabel b ∘ order)) =
        tree.equationRows order (rows i) := by
    simp only [MarginalEquation.rows,TreeConstraints.equationRows,List.map_ofFn,Function.comp_def,coef_eq,rhs_eq,tree]
  have hBoxes :
      (List.ofFn (coordinateBoxRows (a.marginalTableFor b q).enabled)).flatten =
        (List.ofFn order).flatMap (tree.coordRows order) := by
    rw [show coordinateBoxRows (a.marginalTableFor b q).enabled = fun i => tree.coordRows order (order i) from funext hBox]
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]
  have hEquations :
      (List.ofFn (a.equationLabel b ∘ rows)).flatMap (MarginalEquation.rows (List.ofFn (a.columnLabel b ∘ order))) =
        (List.ofFn rows).flatMap (tree.equationRows order) := by
    simp only [List.flatMap_def,List.map_ofFn]
    exact congrArg (fun f : Fin (a.eqCount b) → List (ℚ × List ℚ) => (List.ofFn f).flatten) (funext hEq)
  change ((List.ofFn (a.marginalTableFor b q).cost),
    (List.ofFn (coordinateBoxRows (a.marginalTableFor b q).enabled)).flatten ++
    (List.ofFn (a.equationLabel b ∘ rows)).flatMap (MarginalEquation.rows (List.ofFn (a.columnLabel b ∘ order)))) =
    ((List.ofFn (a.G.coverCost a.reference q ∘ order)), (List.ofFn order).flatMap (tree.coordRows order) ++
      (List.ofFn rows).flatMap (tree.equationRows order))
  rw [hBoxes,hEquations]

end BoundedWeights.ThinInput
