module

public import Solution.Paths.ChainLinkOptions
import Solution.Graph.ForestPaths
import Solution.Graph.ExteriorEncoding
import Solution.Machines.BatchLength
import Solution.Machines.Composition
import Solution.Machines.FamilyEncoding
import Solution.Machines.IndexedChoice
import Solution.Machines.MaskTests
import Solution.Machines.RecordProducts
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms
import Solution.Paths.ChainLinks

/-! For each chain, find two links covering all required edges on that chain. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ChainInput

open Graph

private def linkContext (a : ChainInput) : Word :=
  frameWord (setWord (a.routeUnion (a.nonlocalLinks)))
    (wordBatch ((a.pairOptions).map (a.optionWord)))

private def linkSetup : WordQuery word linkContext := coveredEdges.pair optionPairs

private abbrev ChainJob := (a : ChainInput) × Edges a.G

private def jobWord (x : ChainJob) : Word := frameWord (setWord x.2) (linkContext x.1)

private def required (x : ChainJob) : Edges x.1.G := x.2 ∩ x.1.routeUnion x.1.nonlocalLinks

private def testTable (x : ChainJob) : Word :=
  frameWord (setWord (required x)) (wordBatch (x.1.pairOptions.map x.1.optionWord))

private def jobArgs : WordQuery jobWord testTable :=
  let fields := WordQuery.id jobWord
  (fields.left.intersectMask fields.right.left).pair fields.right.right

private def IsCover (x : ChainJob) (B : Edges x.1.G) : Prop := required x ⊆ x.1.routeUnion B

private def RemainderIndex (x : ChainJob) := Fin x.1.pairOptions.length

private def testWord (z : (x : ChainJob) × RemainderIndex x) : Word :=
  frameWord (List.replicate z.2.val true) (testTable z.1)

private def optionAt (z : (x : ChainJob) × RemainderIndex x) : Edges z.1.1.G := z.1.1.pairOptions[z.2.val]'z.2.isLt

private def readOption : WordQuery testWord (fun z => optionWord z.1.1 (optionAt z)) :=
  let fields := WordQuery.id testWord
  (fields.left.pair fields.right.right).mapOutput Machine.batchAt fun z => by
    have h := Machine.runs_batchAt (z.1.1.pairOptions.map z.1.1.optionWord) z.2.val
      (by simpa only [List.length_map] using z.2.isLt)
    simpa only [List.getElem_map,optionAt] using h

private def checksCover : WordQuery testWord (fun z => [decide (IsCover z.1 (optionAt z))]) :=
  ((WordQuery.id testWord).right.left.pair readOption.right).mapOutput Machine.subsetMask fun z => by
    have h := Machine.runs_subsetMask (required z.1) (z.1.1.routeUnion (optionAt z))
    convert h using 1
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private def chooseCover : Machine :=
  let count := Machine.takeFramePayload.compose Machine.batchUnaryLength
  (count.pairOutput Machine.identityWord).compose (Machine.indexedFirst checksCover.machine readOption.left.machine)

private lemma runs_chooseCover (x : ChainJob) (h : ∃ B ∈ x.1.pairOptions, IsCover x B) :
    ∃ B ∈ x.1.pairOptions, IsCover x B ∧ chooseCover.runs (testTable x) (setWord B) := by
  let n := x.1.pairOptions.length
  let pred (i : Fin n) := decide (IsCover x (optionAt ⟨x,i⟩))
  obtain ⟨B,hB,hCov⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hB
  have hi' : pred i = true := by
    apply decide_eq_true
    change IsCover x (x.1.pairOptions.get i)
    rwa [hi]
  have hn : ((List.finRange n).find? pred).isSome := by
    rw [List.find?_isSome]
    exact ⟨i,List.mem_finRange _,hi'⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hn
  have hpass : pred j = true := List.find?_some hj
  refine ⟨optionAt ⟨x,j⟩,List.getElem_mem j.isLt,of_decide_eq_true hpass,?_⟩
  have hWidth := Machine.runs_compose _ _ _ _ _
    (Machine.runs_takeFramePayload (setWord (required x)) (wordBatch (x.1.pairOptions.map x.1.optionWord)))
    (Machine.runs_batchUnaryLength (x.1.pairOptions.map x.1.optionWord))
  simp only [List.length_map] at hWidth
  have hp := Machine.runs_pairOutput _ _ (testTable x) _ _ hWidth (Machine.runs_identityWord (testTable x))
  have hGo := Machine.runs_indexedFirst checksCover.machine readOption.left.machine n (testTable x) pred
    (fun i => setWord (optionAt ⟨x,i⟩)) j (fun i => checksCover.runs ⟨x,i⟩) (fun i _ => readOption.left.runs ⟨x,i⟩) hj
  exact Machine.runs_compose _ _ _ _ _ hp hGo

private def coverChain : Machine := (jobArgs.machine.compose chooseCover).compose Machine.frameEntry

private lemma runs_coverChain (a : ChainInput) (D : Edges a.G) (hp : a.G.paths a.P) (t : ℕ)
    (hC : a.G.chainCover a.P a.chains.toFinset t) (hD : D ∈ a.chains) :
    ∃ B, B ⊆ a.nonlocalLinks ∧ B.card ≤ 2 ∧
      required ⟨a,D⟩ ⊆ a.routeUnion B ∧
      coverChain.runs (jobWord ⟨a,D⟩) (batchEntryWord (setWord B)) := by
  have hMem : D ∈ a.chains.toFinset := List.mem_toFinset.mpr hD
  obtain ⟨u,v,hne,_,_,hPath,_⟩ := hC.2.1 D hMem
  obtain ⟨B,hB,hCard,hCover⟩ := two_chain_links a.G hp a.chains.toFinset hPath hne
  have h : ∃ B ∈ a.pairOptions, IsCover ⟨a,D⟩ B := by
    refine ⟨B,mem_pairOptions_of_small a hB hCard,?_⟩
    intro e he
    obtain ⟨heD,heN⟩ := mem_inter.mp he
    obtain ⟨f,hf,hef⟩ := mem_biUnion.mp heN
    obtain ⟨b,hb,heb⟩ := hCover f hf e hef heD hMem
    exact mem_biUnion.mpr ⟨b,hb,heb⟩
  obtain ⟨R,hR,hHit,hRun⟩ := runs_chooseCover ⟨a,D⟩ h
  have hr := pairOptions_spec a hR
  exact ⟨R,hr.1,hr.2,hHit,Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (jobArgs.runs ⟨a,D⟩) hRun)
    (by simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry (setWord R))⟩

/-- Compute all chain contributions and merge their selected edge labels. -/
def selectChainLinks : Machine :=
  let fields := WordQuery.id word
  let chainJobs := linkSetup.pair fields.right
  let selections := chainJobs.machine.compose (Machine.mapSharedRecords coverChain)
  (edgeWidth.machine.pairOutput selections).compose Machine.unionMasks

theorem runs_selectChainLinks (a : ChainInput) (hp : a.G.paths a.P) (t : ℕ) (hC : a.G.chainCover a.P a.chains.toFinset t) :
    ∃ B, a.G.chainLinks a.P a.chains.toFinset B ∧ selectChainLinks.runs a.word (setWord B) := by
  classical
  let pick (D : Edges a.G) := if hd : D ∈ a.chains then (runs_coverChain a D hp t hC hd).choose else ∅
  have hPick (D : Edges a.G) (hD : D ∈ a.chains) : pick D ⊆ a.nonlocalLinks ∧ (pick D).card ≤ 2 ∧
      required ⟨a,D⟩ ⊆ a.routeUnion (pick D) ∧ coverChain.runs (jobWord ⟨a,D⟩) (batchEntryWord (setWord (pick D))) := by
    simpa only [pick,dite_eq_left hD] using (runs_coverChain a D hp t hC hD).choose_spec
  let B := a.chains.toFinset.biUnion pick
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨D,hD,heD⟩ := mem_biUnion.mp he
    exact (hPick D (List.mem_toFinset.mp hD)).1 heD
  · calc
      B.card ≤ ∑ D ∈ a.chains.toFinset, (pick D).card := card_biUnion_le
      _ ≤ ∑ _ ∈ a.chains.toFinset, (2 : ℕ) := sum_le_sum fun D hD => (hPick D (List.mem_toFinset.mp hD)).2.1
      _ = _ := by simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  · intro e he f hf
    have hfP := path_subset a.G a.P _ _ hf
    have hfC : f ∈ a.chains.toFinset.biUnion id := hC.1.symm ▸ hfP
    obtain ⟨D,hD,hfD⟩ := mem_biUnion.mp hfC
    have hHit := (hPick D (List.mem_toFinset.mp hD)).2.2.1
      (mem_inter.mpr ⟨hfD,mem_biUnion.mpr ⟨e,he,hf⟩⟩)
    obtain ⟨b,hb,hfb⟩ := mem_biUnion.mp hHit
    exact ⟨b,mem_biUnion.mpr ⟨D,hD,hb⟩,hfb⟩
  · have hRows := Machine.runs_mapSharedRecords coverChain (linkContext a) a.chains setWord
      (fun D => batchEntryWord (setWord (pick D))) (fun D hD => (hPick D hD).2.2.2)
    have hEq : (a.chains.map pick).toFinset.biUnion id = B := by
      ext e
      simp only [B,mem_biUnion,List.mem_toFinset,List.mem_map,id_eq]
      constructor
      · rintro ⟨R,⟨D,hD,rfl⟩,he⟩
        exact ⟨D,hD,he⟩
      · rintro ⟨D,hD,he⟩
        exact ⟨pick D,⟨D,hD,rfl⟩,he⟩
    have hUnion := Machine.runs_unionMasks (a.chains.map pick)
    rw [hEq] at hUnion
    have hRowsWord : a.chains.flatMap (fun D => batchEntryWord (setWord (pick D))) =
        wordBatch ((a.chains.map pick).map setWord) := by simp only [wordBatch,List.map_map,List.flatMap_map,Function.comp_def]
    rw [hRowsWord] at hRows
    have hJobs := (linkSetup.pair (WordQuery.id word).right).runs a
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (edgeWidth.runs a)
      (Machine.runs_compose _ _ _ _ _ hJobs hRows)) hUnion

end BoundedWeights.ChainInput
