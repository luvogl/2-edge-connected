module

public import Solution.Ascending.UpperHeavy
public import Solution.Ascending.UpperEncoding
import Solution.Ascending.EligibilityEncoding
import Solution.Optimization.RationalQueries
import Solution.Optimization.RootedSpanningMachine
import Solution.Optimization.SpanningTree
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Run the fixed assembly generator at the upper prices and test a
rational upper bound on its price-row right-hand side. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph Climb

abbrev AscendingInput.upper (x : AscendingInput) := x.G.upper x.d x.p

private def treeInput : WordQuery AscendingInput.context
    (fun x => frameWord (graphWord x.G) (frameWord (vectorWord x.upper)
      (frameWord (setWord (univ : Edges x.G)) (setWord (∅ : Edges x.G))))) :=
  let graph := (WordQuery.id AscendingInput.context).climbGraph (x := id)
  let width := graph.edgeTicks (G := AscendingInput.G)
  let full := width.univMask
  let empty := (full.diffMask full).castOutput
    (right := fun x => setWord (∅ : Edges x.G)) (fun _ => by rw [sdiff_self]; rfl)
  graph.pair ((upperGuideQuery.castOutput (fun x => guideWord_eq_vector x.upper)).pair (full.pair empty))

private theorem upper_mst_query : ∃ M : Machine, ∀ x : AscendingInput, ∃ q : ℚ,
    M.runs x.context (ratWord q) ∧ (q : ℝ) = x.G.mst x.upper := by
  let machine := treeInput.machine.compose Machine.minimumSpanning
  let vector := upperGuideQuery.castOutput (fun x => guideWord_eq_vector x.upper)
  refine ⟨(machine.pairOutput vector.machine).compose Machine.maskedSum,fun x => ?_⟩
  have hn : 0 < x.G.n := by have := x.valid.1.1; omega
  have hNon (e : E x.G) : 0 ≤ x.upper e := ((x.G.upper_spaced x.valid.2.1 x.valid.2.2.1).1 e).1
  obtain ⟨U,hU,_,_⟩ := spanning_tree_bound x.G x.climb.x x.valid.1.2.2.2.1
    (fun e => (x.upper e : ℝ)) (fun e => Rat.cast_nonneg.mpr (hNon e))
  obtain ⟨T,hT,hTree,_,_,hMin⟩ := Machine.runs_minimumSpanning x.G hn univ ∅ x.upper hNon
    (by simp [forest]) (empty_subset _) (by simp) ⟨U,hU,subset_univ _⟩
  have hRun := Machine.runs_compose _ _ _ _ _ (treeInput.runs x) hT
  refine ⟨x.G.cost x.upper T,Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ hRun (vector.runs x))
    (Machine.runs_maskedSum T x.upper),?_⟩
  rw [x.G.mst_eq_of_minimum hTree]
  · simp [cost,mass,Rat.cast_sum]
  · intro S hS
    have h : (x.G.cost x.upper T : ℝ) ≤ x.G.cost x.upper S := Rat.cast_le.mpr (hMin S hS (subset_univ _))
    simpa only [cost,mass,Rat.cast_sum] using h

private structure AssemblyPrice where
  x : AscendingInput
  H : Edges x.G
  mstCost : ℚ

private def AssemblyPrice.word (a : AssemblyPrice) : Word :=
  frameWord a.x.context (frameWord (setWord a.H) (ratWord a.mstCost))

private def AssemblyPrice.z (a : AssemblyPrice) : ℚ := ∑ e, a.x.upper e*a.x.g e

private def AssemblyPrice.bound (a : AssemblyPrice) : ℚ :=
  a.z + 10^4*a.x.largeMass + 2*10^77*(a.z-a.mstCost)

private def tooExpensive : WordQuery AssemblyPrice.word
    (fun a => [decide (a.bound < a.x.G.cost a.x.upper a.H)]) :=
  let raw := WordQuery.id AssemblyPrice.word
  let selected := raw.right.left
  let prices := raw.left.pipe (upperGuideQuery.reindex AssemblyPrice.x)
  let actual := selected.guideSum (G := fun a : AssemblyPrice => a.x.G) prices
  let graph := raw.left.climbGraph (x := AssemblyPrice.x)
  let z := (graph.edgeTicks (G := fun a : AssemblyPrice => a.x.G)).guideDot prices
    (raw.left.climbGuide (x := AssemblyPrice.x))
  let heavy := (WordQuery.const AssemblyPrice.word (ratWord (10^4))).mulRat
    (raw.left.pipe (largeMassQuery.reindex AssemblyPrice.x))
  let gap := (WordQuery.const AssemblyPrice.word (ratWord (2*10^77))).mulRat (z.subRat raw.right.right)
  ((z.addRat heavy).addRat gap).lessRat actual

private def assemblyGuide : WordQuery AscendingInput.context (fun x => graphWord x.G ++ guideWord x.upper) :=
  ((WordQuery.id AscendingInput.context).climbGraph (x := id)).append upperGuideQuery

private def tagAssembly : Machine :=
  let flag := tooExpensive.machine
  flag.concatOutput (Machine.takeFramePayload.compose Machine.keepFrameContext)

private theorem tag_assembly (a : AssemblyPrice) :
    tagAssembly.runs a.word (decide (a.bound < a.x.G.cost a.x.upper a.H) :: setWord a.H) := by
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload a.x.context
    (frameWord (setWord a.H) (ratWord a.mstCost))) (Machine.runs_keepFrameContext (setWord a.H) (ratWord a.mstCost))
  exact Machine.runs_concatOutput _ _ _ _ _ (tooExpensive.runs a) h

theorem near_assembly (assembly : Machine) (ha : assembles assembly qGrid largeL) :
    ∃ M : Machine, ∀ x : AscendingInput, 1 < x.G.k →
    x.G.excessD x.d x.p x.climb.x ≤ 10^41*(x.G.dot x.d x.climb.x - x.G.mst x.d) →
    x.G.largeWeight x.d x.p ≤ x.G.dot x.d x.climb.x/10^20 →
    (∃ H, M.runs x.context (true :: setWord H) ∧
      assembly.runs (graphWord x.G ++ guideWord x.upper) (setWord H) ∧
      ¬ x.G.priceRow qGrid largeL x.upper H x.climb.x) ∨
    ∃ H, M.runs x.context (false :: setWord H) ∧ x.G.feasible H ∧
      (x.G.cost x.d H : ℝ) ≤ (2-(gain : ℝ))*x.G.dot x.d x.climb.x +
         (cStar : ℝ)*(x.G.dot x.d x.climb.x - x.G.mst x.d) := by
  obtain ⟨mst,hMST⟩ := upper_mst_query
  let outputs := (assemblyGuide.machine.compose assembly).pairOutput mst
  let M := (Machine.identityWord.pairOutput outputs).compose tagAssembly
  refine ⟨M,fun x hk hD hWL => ?_⟩
  obtain ⟨H,hA,hH,_⟩ := ha x.G x.upper x.valid.1.2.1 x.valid.1.2.2.1 hk
    (x.G.upper_spaced x.valid.2.1 x.valid.2.2.1)
  obtain ⟨q,hq,hqEq⟩ := hMST x
  let a : AssemblyPrice := ⟨x,H,q⟩
  have hRun := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ x.context _ _ (Machine.runs_identityWord x.context)
      (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ (assemblyGuide.runs x) hA) hq))
    (tag_assembly a)
  have hZ := x.G.guideDot_cast x.upper x.g
  have hWeight := x.climb.upper_mst x.valid
  have hPrice : (a.bound : ℝ) = x.G.dot x.upper x.climb.x + 10^4*x.G.largeWeight x.d x.p +
      2*(10^7*(largeL : ℝ)/((qGrid : ℝ)-1))*(x.G.dot x.upper x.climb.x-x.G.gridWeight x.d x.p) := by
    have he : 10^7*(largeL : ℝ)/((qGrid : ℝ)-1) = 10^77 := by norm_num [largeL,qGrid]
    rw [he,AssemblyPrice.bound]
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
    change (a.z : ℝ)+10^4*(x.largeMass : ℝ)+2*10^77*((a.z : ℝ)-(q : ℝ)) = _
    rw [hqEq,hWeight,x.largeMass_spec]
    rw [show (a.z : ℝ) = x.G.dot x.upper x.climb.x from hZ]
  by_cases expensive : a.bound < x.G.cost x.upper H
  · have hExp : a.bound < a.x.G.cost a.x.upper a.H := expensive
    rw [decide_eq_true hExp] at hRun
    refine Or.inl ⟨H,hRun,hA,?_⟩
    intro hRow
    have hh := x.climb.heavy_upper_le_large x.valid
    unfold priceRow at hRow
    dsimp only at hRow
    rw [hWeight] at hRow
    have hc : (a.bound : ℝ) < x.G.cost x.upper H := Rat.cast_lt.mpr expensive
    rw [hPrice] at hc
    linarith only [hRow,hc,hh]
  · have hExp : ¬ a.bound < a.x.G.cost a.x.upper a.H := expensive
    rw [decide_eq_false hExp] at hRun
    refine Or.inr ⟨H,hRun,hH,?_⟩
    have hCost : (x.G.cost x.d H : ℝ) ≤ x.G.cost x.upper H := by
      apply Rat.cast_le.mpr
      exact sum_le_sum fun e _ => x.climb.upper_price_dominates x.valid e
    have hCap : (x.G.cost x.upper H : ℝ) ≤ (a.bound : ℝ) := Rat.cast_le.mpr (le_of_not_gt expensive)
    rw [hPrice] at hCap
    exact assembly_near_bound
      (x.G.dot_nonneg (x.G.admissible_nonneg x.valid.2.1) (fun e => (x.valid.1.2.2.2.1.1.1 e).1))
      (sub_nonneg.mpr (x.G.dot_ge_mst x.valid.2.1 x.valid.1.2.2.2.1)) hD
      (x.G.dot_upper_le (fun e => (x.valid.1.2.2.2.1.1.1 e).1) x.valid.2.1 x.valid.2.2.1)
      (x.G.dot_upper_sub_weight_le_excess x.valid.1.2.2.2.1.1 x.valid.2.2.1) hWL (hCost.trans hCap)

end WeightedECSS
