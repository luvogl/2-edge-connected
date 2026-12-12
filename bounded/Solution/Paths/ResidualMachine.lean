module

public import Solution.Paths.ResidualCompletion
import Solution.Optimization.CutPurchaseMachine
import Solution.Paths.ResidualMask
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Encode and solve the supported residual purchase problem. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

@[expose] def residualGuide (G : Graph) (g : Guide G) (A : Edges G) : Guide G :=
  fun e => if e ∈ A then 1 else if e ∈ G.residual A then g e else 0

private lemma residualGuide_cast (G : Graph) (g : Guide G) (A : Edges G) (e : E G) :
    (residualGuide G g A e : ℝ) = residualCapacityPoint G (realPoint g) A e := by
  by_cases hA : e ∈ A <;> by_cases hR : e ∈ G.residual A <;> simp [residualGuide,residualCapacityPoint,realPoint,hA,hR]

private lemma residualGuide_support (G : Graph) (g : Guide G) (A : Edges G) :
    univ.filter (fun e => 0 < residualGuide G g A e) = A ∪ (G.residual A ∩ univ.filter (fun e => 0 < g e)) := by
  ext e
  simp only [mem_filter,mem_univ,true_and,mem_union,mem_inter]
  by_cases hA : e ∈ A <;> by_cases hR : e ∈ G.residual A <;> simp [residualGuide,hA,hR]

private lemma guideWord_eq (G : Graph) (g : Guide G) : guideWord g = (List.ofFn g).flatMap ratWord := by
  simp only [guideWord,List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq]

private noncomputable def positiveGuideBit : Machine :=
  let q := Machine.ratWordAt
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  (zero.concatOutput q).compose Machine.lessRat

private lemma runs_positiveGuideBit (G : Graph) (g : Guide G) (suffix : Word) (e : E G) :
    positiveGuideBit.runs (frameWord (List.replicate e.val true) (guideWord g ++ suffix)) [decide (0 < g e)] := by
  let w := frameWord (List.replicate e.val true) (guideWord g ++ suffix)
  have h := Machine.runs_ratWordAt (List.ofFn g) suffix e.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta,← guideWord_eq G g] at h
  have hZ := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hZ
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hZ h) (Machine.runs_lessRat 0 (g e))

private lemma residualMask_join (G : Graph) (A B : Edges G) :
    (Machine.zipMasks (· || ·)).runs (frameWord (setWord A) (setWord B)) (setWord (A ∪ B)) := by
  have h := Machine.runs_zipMasks (· || ·) (setWord A) (setWord B) (by simp [setWord])
  rwa [zipMasks_setWord (· || ·) A B (A ∪ B) (by simp [Bool.decide_or])] at h

private lemma residualMask_meet (G : Graph) (A B : Edges G) :
    (Machine.zipMasks (· && ·)).runs (frameWord (setWord A) (setWord B)) (setWord (A ∩ B)) := by
  have h := Machine.runs_zipMasks (· && ·) (setWord A) (setWord B) (by simp [setWord])
  rwa [zipMasks_setWord (· && ·) A B (A ∩ B) (by simp [Bool.decide_and])] at h

private noncomputable def prepareResidual : Machine :=
  let graph := Machine.graphPrefix
  let guide := Machine.edgeCount.pairOutput Machine.dropGraph
  let installed := guide.compose Machine.dropRatWords
  let residual := (graph.pairOutput installed).compose Machine.residualMask
  let positive := guide.compose (Machine.indexedBatch positiveGuideBit)
  let available := (residual.pairOutput positive).compose (Machine.zipMasks (· && ·))
  let allowed := (installed.pairOutput available).compose (Machine.zipMasks (· || ·))
  graph.pairOutput (allowed.pairOutput residual)

private lemma runs_prepareResidual (G : Graph) (g : Guide G) (A : Edges G) :
    prepareResidual.runs (graphWord G ++ guideWord g ++ setWord A)
      (frameWord (graphWord G) (frameWord (setWord (univ.filter fun e => 0 < residualGuide G g A e)) (setWord (G.residual A)))) := by
  let tail := guideWord g ++ setWord A
  let w := graphWord G ++ tail
  let positive := univ.filter fun e : E G => 0 < g e
  let R := G.residual A
  have hGraph := Machine.runs_graphPrefix G tail
  have hd := Machine.runs_dropGraph G tail
  have hm := Machine.runs_edgeCount G tail
  have hGuide := Machine.runs_pairOutput _ _ w _ _ hm hd
  have hDrop := Machine.runs_dropRatWords (List.ofFn g) (setWord A) G.m (by simp)
  have hDrop' : Machine.dropRatWords.runs (frameWord (List.replicate G.m true) tail) (setWord A) := by
    have hd' : (List.ofFn g).drop G.m = [] := List.drop_eq_nil_of_le (by simp)
    simpa only [hd',List.flatMap_nil,List.nil_append,← guideWord_eq G g,tail] using hDrop
  have ha := Machine.runs_compose _ _ _ _ _ hGuide hDrop'
  have hRes := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hGraph ha) (Machine.runs_residualMask G A)
  have hBatch := Machine.runs_indexedBatch positiveGuideBit G.m tail _ (runs_positiveGuideBit G g (setWord A))
  rw [flatten_ofFn_singleton] at hBatch
  have hPos : (Machine.indexedBatch positiveGuideBit).runs (frameWord (List.replicate G.m true) tail) (setWord positive) := by
    simpa only [positive,setWord,mem_filter,mem_univ,true_and] using hBatch
  have hPositive := Machine.runs_compose _ _ _ _ _ hGuide hPos
  have hAvail := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hRes hPositive) (residualMask_meet G R positive)
  have hAllowed := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ ha hAvail) (residualMask_join G A (R ∩ positive))
  have h := Machine.runs_pairOutput _ _ w _ _ hGraph (Machine.runs_pairOutput _ _ w _ _ hAllowed hRes)
  simpa only [prepareResidual,w,tail,List.append_assoc,residualGuide_support,positive,R] using h

noncomputable def Machine.completeResidual : Machine :=
  let paid := Machine.takeFramePayload.compose Machine.takeFramePayload
  prepareResidual.compose ((Machine.cutPurchase.pairOutput paid).compose (Machine.zipMasks (· && ·)))

theorem Machine.runs_completeResidual (G : Graph) (hn : 0 < G.n) (g : Guide G) (A : Edges G)
    (hx : G.cutFeasible (realPoint g)) (hA : G.free ⊆ A) :
    ∃ H ⊆ G.residual A, Machine.completeResidual.runs (graphWord G ++ guideWord g ++ setWord A) (setWord H) ∧
      (G.price H : ℝ) ≤ 2*G.spend (realPoint g) (G.residual A) ∧ G.feasible (A ∪ H) := by
  let q := residualGuide G g A
  let R := G.residual A
  have hq (e : E G) : 0 ≤ q e ∧ q e ≤ 1 := by
    have h := residualCapacityPoint_box G hx A e
    rw [← residualGuide_cast G g A e] at h
    exact_mod_cast h
  have hcut (S : Shore G) (hS : G.proper S) : 2 ≤ ∑ e ∈ G.cut univ S, (q e : ℝ) := by
    simpa only [q,residualGuide_cast] using residualCapacityPoint_cut G hx A hA S hS
  obtain ⟨B,hRun,hB,hPos,hPrice⟩ := Machine.runs_cutPurchase G hn R q hq hcut
  have hSup (e : E G) (he : e ∈ B) : 0 < residualCapacityPoint G (realPoint g) A e := by
    rw [← residualGuide_cast G g A e]
    exact_mod_cast hPos e he
  have hPrice' : (∑ e ∈ B, if e ∈ R then (G.c e : ℝ) else 0) ≤
      2 * ∑ e, (if e ∈ R then (G.c e : ℝ) else 0) * residualCapacityPoint G (realPoint g) A e := by
    simpa only [q,residualGuide_cast] using hPrice
  obtain ⟨hSub,hCost,hFeas⟩ := residualCompletion_projection G A B hB hSup hPrice'
  let allowed : Edges G := univ.filter fun e => 0 < q e
  let args := frameWord (setWord allowed) (setWord R)
  let prep := frameWord (graphWord G) args
  have hPaid := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (graphWord G) args)
    (Machine.runs_takeFramePayload (setWord allowed) (setWord R))
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ prep _ _ hRun hPaid) (residualMask_meet G B R)
  exact ⟨B ∩ R,hSub,Machine.runs_compose _ _ _ _ _ (runs_prepareResidual G g A) h,hCost,hFeas⟩

/-- lem:residual-completion -/
theorem residual_completion : ∃ M : Machine, ∀ (G : Graph) (K : ℚ) (g : Guide G) (P A : Edges G),
    G.pathContext K (realPoint g) → G.pathOutcome P → G.prepared K P A →
    ∃ H ⊆ G.residual A, M.runs (graphWord G ++ guideWord g ++ setWord A) (setWord H) ∧
      (G.price H : ℝ) ≤ 2*G.spend (realPoint g) (G.residual A) ∧ G.feasible (A ∪ H) := by
  refine ⟨Machine.completeResidual,?_⟩
  intro G K g P A hx hp ha
  have hA : G.free ⊆ A := by
    obtain ⟨C,Y,B,_,_,_,rfl⟩ := ha
    exact hp.1.trans (subset_union_left.trans subset_union_left)
  exact Machine.runs_completeResidual G (by have := hx.1.2.1; omega) g A hx.1.2.2.2.2 hA

end BoundedWeights
