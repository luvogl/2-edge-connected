module

public import Solution.ThinSets.CoverOptimization
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Lay out the cover optimizer's marginal coordinates in vertex, edge, and bag order. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS.ThinInput

abbrev stateCount (a : ThinInput) (b : ℕ) := (a.G.n*a.G.n+1)^b*2

@[expose] def stateOrder (a : ThinInput) (b : ℕ) : Fin (a.stateCount b) ≃ a.G.CoverState b :=
  bagStateCode (a.G.n*a.G.n) b

@[expose] def edgeOrder (a : ThinInput) : Fin a.T.card ≃ a.T := (a.T.orderIsoOfFin rfl).toEquiv

abbrev nodeCount (a : ThinInput) (b : ℕ) := a.G.n*a.stateCount b
abbrev pairCount (a : ThinInput) (b : ℕ) := a.T.card*(a.stateCount b*a.stateCount b)
abbrev coordCount (a : ThinInput) (b : ℕ) := a.nodeCount b+a.pairCount b
abbrev marginalCount (a : ThinInput) (b : ℕ) := a.T.card*a.stateCount b
abbrev eqCount (a : ThinInput) (b : ℕ) := a.G.n+(a.marginalCount b+a.marginalCount b)

abbrev Coord (a : ThinInput) (b : ℕ) := TreeConstraints.Coord (V := V a.G) (E := a.T) (S := a.G.CoverState b)
abbrev Equation (a : ThinInput) (b : ℕ) := TreeConstraints.Equation (V := V a.G) (E := a.T) (S := a.G.CoverState b)

@[expose] def nodeOrder (a : ThinInput) (b : ℕ) : Fin (a.nodeCount b) ≃ V a.G × a.G.CoverState b :=
  finProdFinEquiv.symm.trans ((Equiv.refl (V a.G)).prodCongr (a.stateOrder b))

@[expose] def pairOrder (a : ThinInput) (b : ℕ) : Fin (a.pairCount b) ≃ a.T × a.G.CoverState b × a.G.CoverState b :=
  finProdFinEquiv.symm.trans (a.edgeOrder.prodCongr
    (finProdFinEquiv.symm.trans ((a.stateOrder b).prodCongr (a.stateOrder b))))

@[expose] def coordOrder (a : ThinInput) (b : ℕ) : Fin (a.coordCount b) ≃ a.Coord b :=
  finSumFinEquiv.symm.trans ((a.nodeOrder b).sumCongr (a.pairOrder b))

@[expose] def marginalOrder (a : ThinInput) (b : ℕ) : Fin (a.marginalCount b) ≃ a.T × a.G.CoverState b :=
  finProdFinEquiv.symm.trans (a.edgeOrder.prodCongr (a.stateOrder b))

@[expose] def equationOrder (a : ThinInput) (b : ℕ) : Fin (a.eqCount b) ≃ a.Equation b :=
  finSumFinEquiv.symm.trans ((Equiv.refl (V a.G)).sumCongr
    (finSumFinEquiv.symm.trans ((a.marginalOrder b).sumCongr (a.marginalOrder b))))

@[expose] def coverLP (a : ThinInput) (b : ℕ) (q : ℚ) : RationalLP :=
  (a.G.coverTree a.T a.tree.1 a.r a.U b).marginalLP (a.coordOrder b) (a.equationOrder b) (a.G.coverCost a.reference q)

theorem runs_coverLP (a : ThinInput) (b : ℕ) (q : ℚ) :
    ∃ s : V a.G → a.G.CoverState b, let tree := a.G.coverTree a.T a.tree.1 a.r a.U b
      tree.assignment s ∧
      (let labels := a.G.stateLabels a.T a.r s
       ∀ D Z, a.G.pricedCover a.T b a.U D Z →
          a.G.coverValue a.T q labels.shadows (labels.backups a.U) ≤ a.G.coverValue a.T q D Z) ∧
      Machine.optimizeLinearProgram.runs (a.coverLP b q).word
        ((List.ofFn (tree.atom s ∘ a.coordOrder b)).flatMap ratWord) := by
  let tree := a.G.coverTree a.T a.tree.1 a.r a.U b
  obtain ⟨empty,hEmpty,_,_⟩ := a.G.coverTree_of_priced a.tree.1 a.reference (a.G.pricedCover_empty a.T b a.U)
  obtain ⟨s,hs,hOpt,hRun⟩ := tree.optimize (a.coordOrder b) (a.equationOrder b) (a.G.coverCost a.reference q) ⟨empty,hEmpty⟩
  refine ⟨s,hs,?_,hRun⟩
  dsimp only
  intro D Z hDZ
  obtain ⟨d,hd,hD,hZ⟩ := a.G.coverTree_of_priced a.tree.1 a.reference hDZ
  have hCompare := hOpt d hd
  rw [a.G.coverCost_total a.tree.1 a.reference q hd,a.G.coverCost_total a.tree.1 a.reference q hs,hD,hZ] at hCompare
  exact neg_le_neg_iff.mp hCompare

end WeightedECSS.ThinInput
