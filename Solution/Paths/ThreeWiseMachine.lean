module

public import Solution.Paths.StateInput
public import Solution.Paths.StateValues
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryBounds
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Enumerate the state words in seed order using the canonical component ranks. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def stateAtVertex (K : ℚ) (hk : 1 ≤ K) : Machine :=
  let v := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let seed := args.compose (Machine.keepFrameContext.compose Machine.unaryToNat)
  let dataWord := args.compose Machine.takeFramePayload
  let k := dataWord.compose Machine.keepFrameContext
  let rest := dataWord.compose Machine.takeFramePayload
  let d := rest.compose Machine.keepFrameContext
  let ranks := rest.compose (Machine.takeFramePayload.compose Machine.takeFramePayload)
  let rank := (v.pairOutput ranks).compose Machine.natWordAt
  (k.pairOutput (d.pairOutput (rank.pairOutput seed))).compose (Machine.stateValue K hk)

private lemma runs_stateAtVertex (G : Graph) (K : ℚ) (hk : 1 ≤ K) (i : Fin (stateCount K G.k)) (v : V G) :
    let C := G.comp v
    let t := entryState G K hk i C
    (stateAtVertex K hk).runs (frameWord (List.replicate v.val true)
      (frameWord (List.replicate i.val true) (stateAssignmentInput G K))) (natWord t.1.val ++ [t.2]) := by
  let idx := List.replicate v.val true
  let I := List.replicate i.val true
  let N := List.replicate G.n true
  let D := List.replicate (siteDimension K G.k) true
  let C := natWord G.k
  let R := stateRankWord G
  let rest := frameWord D (frameWord N R)
  let dataWord := frameWord C rest
  let args := frameWord I dataWord
  let w := frameWord idx args
  have hv := Machine.runs_keepFrameContext idx args
  have hArgs := Machine.runs_takeFramePayload idx args
  have hi := Machine.runs_compose _ _ _ _ _ hArgs
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext I dataWord) (Machine.runs_unaryToNat i.val))
  have hData := Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_takeFramePayload I dataWord)
  have hk' := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_keepFrameContext C rest)
  have hRest := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload C rest)
  have hD := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext D (frameWord N R))
  have hR := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload D (frameWord N R)) (Machine.runs_takeFramePayload N R))
  let rows := List.ofFn fun j : V G => (G.componentRanks (G.comp j)).val
  have hr := Machine.runs_natWordAt rows [] v.val (by simpa only [rows,List.length_ofFn] using v.isLt)
  have hRows : rows.flatMap natWord ++ [] = R := by
    simp only [R,stateRankWord,rows,List.append_nil,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [hRows] at hr
  simp only [rows,List.getElem_ofFn,Fin.eta] at hr
  have hRank := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hR) hr
  have hFields := Machine.runs_pairOutput _ _ w _ _ hk'
    (Machine.runs_pairOutput _ _ w _ _ hD (Machine.runs_pairOutput _ _ w _ _ hRank hi))
  exact Machine.runs_compose _ _ w _ _ hFields (Machine.runs_stateValue G K hk i (G.comp v))

private noncomputable def stateForSeed (K : ℚ) (hk : 1 ≤ K) : Machine :=
  let fields := Machine.takeFramePayload
  let d := fields.compose Machine.takeFramePayload
  let n := d.compose (Machine.takeFramePayload.compose Machine.keepFrameContext)
  (n.pairOutput Machine.identityWord).compose (Machine.indexedBatch (stateAtVertex K hk))

private lemma runs_stateForSeed (G : Graph) (K : ℚ) (hk : 1 ≤ K) (i : Fin (stateCount K G.k)) :
    (stateForSeed K hk).runs (frameWord (List.replicate i.val true) (stateAssignmentInput G K))
      (G.stateWord (entryState G K hk i)) := by
  let I := List.replicate i.val true
  let N := List.replicate G.n true
  let D := List.replicate (siteDimension K G.k) true
  let C := natWord G.k
  let R := stateRankWord G
  let rest := frameWord D (frameWord N R)
  let dataWord := frameWord C rest
  let w := frameWord I dataWord
  have hData := Machine.runs_takeFramePayload I dataWord
  have hD := Machine.runs_compose _ _ _ _ _ hData (Machine.runs_takeFramePayload C rest)
  have hN := Machine.runs_compose _ _ _ _ _ hD (Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload D (frameWord N R)) (Machine.runs_keepFrameContext N R))
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hN (Machine.runs_identityWord w))
    (Machine.runs_indexedBatch (stateAtVertex K hk) G.n w _ (runs_stateAtVertex G K hk i))

private noncomputable def renderStates (K : ℚ) (hk : 1 ≤ K) : Machine :=
  (Machine.keepFrameContext.compose Machine.unaryToNat).concatOutput (Machine.indexedBatch (stateForSeed K hk))

private lemma runs_renderStates (G : Graph) (K : ℚ) (hk : 1 ≤ K) :
    (renderStates K hk).runs (frameWord (List.replicate (stateCount K G.k) true) (stateAssignmentInput G K))
      (listWord G.stateWord (List.ofFn (entryState G K hk))) := by
  let n := stateCount K G.k
  let payload := stateAssignmentInput G K
  let input := frameWord (List.replicate n true) payload
  have hCount := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (List.replicate n true) payload)
    (Machine.runs_unaryToNat n)
  have hBatch := Machine.runs_indexedBatch (stateForSeed K hk) n payload _ (runs_stateForSeed G K hk)
  have h := Machine.runs_concatOutput _ _ input _ _ hCount hBatch
  simpa only [renderStates,listWord,List.flatMap_def,List.map_ofFn,Function.comp_def,List.length_ofFn] using h

noncomputable def Machine.threeWiseRecords (K : ℚ) (hK : 1 ≤ K) : Machine :=
  (Machine.prepareStateList K).compose (Machine.indexedBatch ((stateForSeed K hK).compose Machine.frameEntry))

theorem Machine.runs_threeWiseRecords (G : Graph) (K : ℚ) (hK : 1 ≤ K) :
    ∃ S : List (G.levelState (layers K)), Machine.runs (Machine.threeWiseRecords K hK) (graphWord G)
      (wordBatch (S.map G.stateWord)) ∧ G.admissible (S.map fun s => (s,1/(S.length : ℝ))) := by
  let S := List.ofFn (entryState G K hK)
  refine ⟨S,?_,admissible_entry_states G K hK⟩
  have hBatch := Machine.runs_indexedBatch ((stateForSeed K hK).compose Machine.frameEntry)
    (stateCount K G.k) (stateAssignmentInput G K) (fun i => batchEntryWord (G.stateWord (entryState G K hK i)))
    (fun i => Machine.runs_compose _ _ _ _ _ (runs_stateForSeed G K hK i) (by
      simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (G.stateWord (entryState G K hK i))))
  simp only [S,wordBatch,List.flatMap_def,List.map_ofFn,Function.comp_def]
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_prepareStateList G K) hBatch

/-- lem:derand. The uniform list can contain repeated assignments. -/
theorem three_wise_states (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine, ∀ G : Graph,
    let l := layers K
    let q := nextPower (max G.k (2*l))
    ∃ S : List (G.levelState l), S.length = q^3 ∧
      M.runs (graphWord G) (listWord G.stateWord S) ∧
      G.admissible (S.map fun s => (s, 1/(S.length : ℝ))) := by
  refine ⟨(Machine.prepareStateList K).compose (renderStates K hK),?_⟩
  intro G
  refine ⟨List.ofFn (entryState G K hK),List.length_ofFn,?_,admissible_entry_states G K hK⟩
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_prepareStateList G K) (runs_renderStates G K hK)

end BoundedWeights
