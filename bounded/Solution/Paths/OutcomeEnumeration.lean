module

public import Solution.Rounding.OracleInput
import Solution.Machines.Composition
import Solution.Machines.RecordProducts
import Solution.Paths.LayerMatchingLaw
import Solution.Paths.LayeredMatching
import Solution.Paths.LayeredOutcomes
import Solution.Paths.ThreeWiseMachine
import Solution.Probability.Conditional

/-! List every trimmed path mask in the conditional distributions. -/

public section
noncomputable section
open Finset hiding expect
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

private abbrev StateInput (K : ℚ) := (a : OracleInput) × a.G.levelState (layers K)

private def stateWord (K : ℚ) (x : StateInput K) : Word := frameWord (x.1.G.stateWord x.2) x.1.word

private def stateArgs (K : ℚ) : WordQuery (stateWord K) (fun x => graphWord x.1.G ++ guideWord x.1.guide ++ x.1.G.stateWord x.2) :=
  let f := WordQuery.id (stateWord K)
  ((f.right.pipe (graph.reindex Sigma.fst)).append (f.right.pipe (guideVector.reindex Sigma.fst))).append f.left

private def oneState (K : ℚ) : Machine := (stateArgs K).machine.compose (Machine.layeredPathForestWith K true)

def enumerateOutcomes (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let states := graph.machine.compose (Machine.threeWiseRecords K hK)
  (Machine.identityWord.pairOutput states).compose (Machine.mapSharedRecords (oneState K))

theorem runs_enumerateOutcomes (a : OracleInput) (K : ℚ) (hK : 1 ≤ K) (hx : a.G.pathContext K (realPoint a.guide)) :
    ∃ xs : List (Edges a.G), ∃ w : List (Edges a.G × ℝ),
      (enumerateOutcomes K hK).runs a.word (wordBatch (xs.map setWord)) ∧
      (∀ M, M ∈ xs ↔ ∃ d ∈ w, d.1 = M) ∧
      (∀ d ∈ w, 0 ≤ d.2 ∧ a.G.pathOutcome (a.G.free ∪ d.1) ∧ d.1 ⊆ a.G.terminalLinks) ∧
      (w.map Prod.snd).sum = 1 ∧
      expect w (fun A => a.G.price A) ≤ a.G.z (realPoint a.guide) ∧
      expect w (fun A => (a.G.components (a.G.free ∪ A)).card) ≤ a.G.pathBound K (realPoint a.guide) := by
  classical
  let G := a.G
  let g := a.guide
  obtain ⟨S,hSRun,hS⟩ := Machine.runs_threeWiseRecords G K hK
  choose mixes hLaw hRun using (Machine.runs_layeredPathForestWith G K g hx true)
  let L (s : G.levelState (layers K)) := G.layeredOutcomeList (mixes s)
  let states := S.map fun s => (s,1/(S.length : ℝ))
  let w := conditionalLaw states L (fun o => o.2)
  let xs := S.flatMap fun s => (L s).map (fun o => o.1.2)
  have hSpec (s : G.levelState (layers K)) := G.layeredOutcomeList_spec K g hx s (mixes s) (hLaw s)
  refine ⟨xs,w,?_,?_,?_,conditionalLaw_sum _ _ _ hS.2.1 (fun s => (hSpec s).1),?_⟩
  · have hStep := Machine.runs_mapSharedRecords (oneState K) a.word S G.stateWord
      (fun s => wordBatch ((L s).map (fun o => setWord o.1.2))) (fun s _ =>
        Machine.runs_compose _ _ _ _ _ ((stateArgs K).runs ⟨a,s⟩) (by simpa only [L,ite_true] using hRun s))
    have hRows : S.flatMap (fun s => wordBatch ((L s).map (fun o => setWord o.1.2))) = wordBatch (xs.map setWord) := by
      simp only [xs,wordBatch,List.map_flatMap,List.flatMap_assoc,List.map_map,List.flatMap_map,Function.comp_def]
    rw [hRows] at hStep
    exact Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ a.word _ _ (Machine.runs_identityWord a.word)
        (Machine.runs_compose _ _ _ _ _ (graph.runs a) hSRun)) hStep
  · intro M
    constructor
    · intro h
      obtain ⟨s,hs,hd⟩ := List.mem_flatMap.mp h
      obtain ⟨d,hd,hM⟩ := List.mem_map.mp hd
      let f : G.levelState (layers K) × ℝ := (s,1/(S.length : ℝ))
      have hf : f ∈ states := List.mem_map.mpr ⟨s,hs,rfl⟩
      exact ⟨(d.1.2,f.2*(d.2 : ℝ)),mem_conditionalLaw.mpr ⟨f,hf,d,hd,rfl⟩,hM⟩
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨s,hs,o,ho,rfl⟩ := mem_conditionalLaw.mp hd
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      exact List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨o,ho,rfl⟩⟩
  · intro d hd
    obtain ⟨p,hp,o,ho,rfl⟩ := mem_conditionalLaw.mp hd
    have hO := (hSpec p.1).2.1 o ho
    refine ⟨mul_nonneg (hS.1 p hp) (by exact_mod_cast (hSpec p.1).1.1 o ho),hO.2.2,?_⟩
    intro e he
    obtain ⟨arc,harc,rfl⟩ := mem_image.mp (hO.2.1.1 he)
    exact (positiveArc G arc (hO.1.1 arc harc)).1
  · obtain ⟨hCost,hComps⟩ := layered_outcome_bounds G K g hx L
      (fun s => (hSpec s).2.2.1) (fun s => (hSpec s).2.2.2) states hS
    constructor <;> rw [show w = conditionalLaw states L (fun o => o.2) from rfl,expect_conditionalLaw]
    · exact hCost
    · exact hComps

end BoundedWeights.OracleInput
