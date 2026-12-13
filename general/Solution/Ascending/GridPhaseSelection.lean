module

public import Solution.Ascending.GridCandidates
import Solution.Machines.BatchLength
import Solution.Machines.IndexedMinimum
import Solution.Machines.UnaryLookups
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Minimize the full-range excess over the rational phase candidates. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph

private noncomputable def readCandidate : Machine :=
  ((Machine.frameField 0).pairOutput (Machine.frameField 1)).compose Machine.batchAt

private theorem runs_readCandidate (G : Graph) (g d : Guide G) (i : Fin (G.phaseCandidates d).length) :
    readCandidate.runs (frameWord (List.replicate i.val true)
      (frameWord (wordBatch ((G.phaseCandidates d).map ratWord)) (gridData G g d)))
      (ratWord (G.phaseCandidates d)[i.val]) := by
  let candidates := (G.phaseCandidates d).map ratWord
  let fields := List.replicate i.val true :: wordBatch candidates :: gridDataFields G g d
  let w := frameFields fields
  have hi : (Machine.frameField 0).runs w (List.replicate i.val true) := Machine.runs_frameField fields [] 0 (by simp [fields])
  have hs : (Machine.frameField 1).runs w (wordBatch candidates) := Machine.runs_frameField fields [] 1 (by simp [fields])
  have h := Machine.runs_batchAt candidates i.val (by simpa only [candidates,List.length_map] using i.isLt)
  simp only [candidates,List.getElem_map] at h
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hi hs) h

private noncomputable def candidatePhaseScore : Machine :=
  (readCandidate.pairOutput (Machine.dropFrameFields 2)).compose Machine.gridPhaseScore

private theorem runs_candidatePhaseScore (G : Graph) (g d : Guide G) (hn : 0 < G.n)
    (i : Fin (G.phaseCandidates d).length) :
    candidatePhaseScore.runs (frameWord (List.replicate i.val true)
      (frameWord (wordBatch ((G.phaseCandidates d).map ratWord)) (gridData G g d)))
      (ratWord (∑ j ∈ range G.phaseBandCount, G.phaseDeficit g d (G.phaseCandidates d)[i.val] j)) := by
  let candidates := (G.phaseCandidates d).map ratWord
  let fields := List.replicate i.val true :: wordBatch candidates :: gridDataFields G g d
  let w := frameFields fields
  have hd : (Machine.dropFrameFields 2).runs w (gridData G g d) :=
    Machine.runs_dropFrameFields fields [] 2 (by simp [fields])
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ (runs_readCandidate G g d i) hd)
    (Machine.runs_gridPhaseScore G hn g d (G.phaseCandidates d)[i.val])

private noncomputable def candidateMinimum : Machine :=
  let count := (Machine.frameField 0).compose Machine.batchUnaryLength
  (count.pairOutput Machine.identityWord).compose (Machine.indexedMinimum candidatePhaseScore readCandidate)

private theorem runs_candidateMinimum (candidates : List ℚ) (data : Word) (q : ℚ → ℚ)
    (hne : candidates ≠ [])
    (hscore : ∀ i : Fin candidates.length, candidatePhaseScore.runs (frameWord (List.replicate i.val true)
      (frameWord (wordBatch (candidates.map ratWord)) data)) (ratWord (q candidates[i.val])))
    (hread : ∀ i : Fin candidates.length, readCandidate.runs (frameWord (List.replicate i.val true)
      (frameWord (wordBatch (candidates.map ratWord)) data)) (ratWord candidates[i.val])) :
    ∃ b ∈ candidates, candidateMinimum.runs (frameWord (wordBatch (candidates.map ratWord)) data) (ratWord b) ∧
      ∀ c ∈ candidates, q b ≤ q c := by
  let batch := wordBatch (candidates.map ratWord)
  let w := frameWord batch data
  let n := candidates.length
  have hb : (Machine.frameField 0).runs w batch :=
    Machine.runs_frameField [batch] data 0 (by simp)
  have hc := Machine.runs_batchUnaryLength (candidates.map ratWord)
  rw [List.length_map] at hc
  have hcount := Machine.runs_compose _ _ w _ _ hb hc
  have hparam := Machine.runs_pairOutput _ _ w _ _ hcount (Machine.runs_identityWord w)
  have hpos : 0 < n := List.length_pos_iff.mpr hne
  obtain ⟨i,hi,h⟩ := Machine.runs_indexedMinimum candidatePhaseScore readCandidate hpos w
    (fun i => q candidates[i.val]) (fun i => ratWord candidates[i.val]) hscore hread
  refine ⟨candidates[i.val],List.getElem_mem _,Machine.runs_compose _ _ w _ _ hparam h,?_⟩
  intro c hc
  obtain ⟨j,hj,hval⟩ := List.mem_iff_getElem.mp hc
  have hm := hi (⟨j,hj⟩ : Fin n)
  change _ ≤ q candidates[j] at hm
  exact hval ▸ hm

private noncomputable def choosePhase : Machine :=
  (Machine.gridCandidates.pairOutput Machine.identityWord).compose candidateMinimum

private theorem runs_choosePhase (G : Graph) (g d : Guide G) (hn : 0 < G.n) :
    ∃ b ∈ G.phaseBreakpoints d G.phaseScales,
      choosePhase.runs (gridData G g d) (ratWord b) ∧
      ∀ c ∈ G.phaseBreakpoints d G.phaseScales,
        (∑ j ∈ range G.phaseBandCount, G.phaseDeficit g d b j) ≤
        ∑ j ∈ range G.phaseBandCount, G.phaseDeficit g d c j := by
  let candidates := G.phaseCandidates d
  let data := gridData G g d
  let q (b : ℚ) := ∑ j ∈ range G.phaseBandCount, G.phaseDeficit g d b j
  have hdata := Machine.runs_pairOutput _ _ data _ _ (Machine.runs_gridCandidates G g d) (Machine.runs_identityWord data)
  have hne : candidates ≠ [] := List.cons_ne_nil _ _
  obtain ⟨b,hb,hselect,hmin⟩ := runs_candidateMinimum candidates data q hne
    (runs_candidatePhaseScore G g d hn) (runs_readCandidate G g d)
  exact ⟨b,(G.phaseCandidates_mem d b).mp hb,Machine.runs_compose _ _ data _ _ hdata hselect,
    fun c hc => hmin c ((G.phaseCandidates_mem d c).mpr hc)⟩

noncomputable def Machine.gridBestPhase : Machine := choosePhase.pairOutput Machine.identityWord

theorem Machine.runs_gridBestPhase (G : Graph) (g d : Guide G) (hx : G.context (realPoint g)) (hd : G.admissible d) :
    ∃ b ∈ G.phaseBreakpoints d G.phaseScales,
      Machine.gridBestPhase.runs (gridData G g d) (frameWord (ratWord b) (gridData G g d)) ∧
      phaseExcess (G.priceExcess d (realPoint g)) (qGrid : ℝ) (G.phaseScale 0 : ℝ) G.phaseBandCount (b : ℝ) ≤
        10^41*(G.dot d (realPoint g) - G.mst d) := by
  have hn : 0 < G.n := by have := hx.1; omega
  obtain ⟨b,hb,hselect,hmin⟩ := runs_choosePhase G g d hn
  refine ⟨b,hb,Machine.runs_pairOutput _ _ _ _ _ hselect (Machine.runs_identityWord _),?_⟩
  obtain ⟨c,hc,hgood⟩ := G.exists_good_phase hx hd
  have hle : ((∑ j ∈ range G.phaseBandCount, G.phaseDeficit g d b j : ℚ) : ℝ) ≤
      ((∑ j ∈ range G.phaseBandCount, G.phaseDeficit g d c j : ℚ) : ℝ) := by exact_mod_cast hmin c hc
  rw [G.phaseDeficit_sum_eq,G.phaseDeficit_sum_eq] at hle
  exact hle.trans hgood

end WeightedECSS
