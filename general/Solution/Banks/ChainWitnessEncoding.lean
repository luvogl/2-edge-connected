module

public import Solution.Banks.FirstChainPurchase
public import Solution.Banks.PathCoordinateEncoding
import all Solution.Banks.ChainTriplePlan
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.PathCoordinateEncoding
import all Solution.Banks.PathOrientationEncoding
import all Solution.Banks.PathConnectorEncoding
import all Solution.Banks.PathConnectors
import all Solution.Banks.BankWeights
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.CyclePurchaseEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryIndices
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Record the witnesses and greedily select disjoint triples in vertex order. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def ChainPurchaseInput.pathData (c : ChainPurchaseInput) : PathData := c.chains.pathData

private def ChainPurchaseInput.word (c : ChainPurchaseInput) : Word :=
  frameWord c.p.data.labelWord c.pathData.word

private def ChainPurchaseInput.rankWord (c : ChainPurchaseInput) : Word :=
  frameWord c.p.data.labelWord (frameWord c.pathData.rankedWord (setWord c.intrachain))

private def intrachainQuery : WordQuery ChainPurchaseInput.word (fun c => setWord c.intrachain) :=
  let raw := WordQuery.id ChainPurchaseInput.word
  let X := raw.left.left.left.right.right.right.right.left
  let ext := (raw.right.left.pair (raw.right.right.pair X)).mapOutput Machine.componentCandidates
    (fun c => Machine.runs_componentCandidates c.p.Q c.banks c.p.X)
  (difference X ext).castOutput fun c => by
    congr 1
    ext e
    simp only [mem_sdiff,componentCandidates,ChainPurchaseInput.intrachain,mem_filter,not_and,not_not]
    tauto

private def prepareChainRanks : WordQuery ChainPurchaseInput.word ChainPurchaseInput.rankWord :=
  let raw := WordQuery.id ChainPurchaseInput.word
  let ranked := raw.right.pipe (preparePathRanks.reindex ChainPurchaseInput.pathData)
  raw.left.pair (ranked.pair intrachainQuery)

private abbrev CenterIndex := (c : ChainPurchaseInput) × V c.p.Q
private def centerRankWord (a : CenterIndex) : Word :=
  frameWord (List.replicate a.2.val true) a.1.rankWord

private def rankRecord (v : CenterIndex) : Word := List.replicate (v.1.rank v.2) true

private def rankedCenterTicks : WordQuery centerRankWord rankRecord :=
  let raw := WordQuery.id centerRankWord
  raw.left.batchLookup (n := fun a : CenterIndex => a.1.p.Q.n) (i := fun a => a.2)
    (record := fun a v => List.replicate (a.1.rank v) true) raw.right.right.left.right

private abbrev CenterEdge := (a : CenterIndex) × E a.1.p.G
private def centerEdgeWord (a : CenterEdge) : Word :=
  frameWord (List.replicate a.2.val true) (centerRankWord a.1)

private def centerEdgePath (a : CenterEdge) : PathEdge := ⟨a.1.1.pathData,a.2⟩

private def centerEdgeRanks : WordQuery centerEdgeWord (fun a => rankedEdgeWord (centerEdgePath a)) :=
  let raw := WordQuery.id centerEdgeWord
  raw.left.pair raw.right.right.right.left

private def centerWitnessBit : WordQuery centerEdgeWord (fun a =>
    [decide (a.2 ∈ a.1.1.witnessMask (a.1.1.rank a.1.2))]) :=
  let raw := WordQuery.id centerEdgeWord
  let lower := centerEdgeRanks.pipe (lowRankTicks.reindex centerEdgePath)
  let upper := centerEdgeRanks.pipe (highRankTicks.reindex centerEdgePath)
  let mid := raw.right.pipe (rankedCenterTicks.reindex Sigma.fst)
  let sel := raw.left.maskBit raw.right.right.right.right
  (sel.andBit ((lower.natValue.compareNat mid.natValue).andBit (mid.natValue.compareNat upper.natValue))).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and,← Bool.decide_and]
    apply decide_eq_decide.mpr
    change (a.2 ∈ a.1.1.intrachain ∧
      a.1.1.lo a.2 < a.1.1.rank a.1.2 ∧ a.1.1.rank a.1.2 < a.1.1.hi a.2) ↔ _
    exact (mem_filter (s := a.1.1.intrachain)
      (p := fun e => a.1.1.lo e < a.1.1.rank a.1.2 ∧ a.1.1.rank a.1.2 < a.1.1.hi e)).symm

private def centerWitnessMaskQuery : WordQuery centerRankWord (fun a =>
    setWord (a.1.witnessMask (a.1.rank a.2))) :=
  let raw := WordQuery.id centerRankWord
  let m := raw.right.left.left.pipe (dataLabelTicks.reindex fun a : CenterIndex => a.1.p.data)
  ((m.pair raw).writeMask (n := fun a => a.1.p.G.m) (dataWord := centerRankWord)
    (p := fun a (e : E a.1.p.G) => e ∈ a.1.witnessMask (a.1.rank a.2)) centerWitnessBit).castOutput
      (fun a => by congr 1; ext e; simp)

private def centerWitnessTable (c : ChainPurchaseInput) : Word :=
  wordBatch (List.ofFn fun v : V c.p.Q => setWord (c.witnessMask (c.rank v)))

private def chainVertexWidth : WordQuery ChainPurchaseInput.rankWord (fun c => List.replicate c.p.Q.n true) :=
  (WordQuery.id ChainPurchaseInput.rankWord).right.left.left.pipe (pathVertexTicks.reindex ChainPurchaseInput.pathData)

private def centerWitnessTableQuery : WordQuery ChainPurchaseInput.rankWord centerWitnessTable :=
  (chainVertexWidth.pair (WordQuery.id ChainPurchaseInput.rankWord)).indexedFramed
    (n := fun a => a.p.Q.n) (dataWord := ChainPurchaseInput.rankWord)
    (entry := fun a v => setWord (a.witnessMask (a.rank v))) centerWitnessMaskQuery

private def ChainPurchaseInput.witnessWord (c : ChainPurchaseInput) : Word :=
  frameWord c.rankWord (centerWitnessTable c)

private def prepareCenterWitnesses : WordQuery ChainPurchaseInput.word ChainPurchaseInput.witnessWord :=
  prepareChainRanks.pipe ((WordQuery.id ChainPurchaseInput.rankWord).pair centerWitnessTableQuery)

private def centerWitnessWord (a : CenterIndex) : Word :=
  frameWord (List.replicate a.2.val true) a.1.witnessWord

private def cachedWitnessMask : WordQuery centerWitnessWord (fun a => setWord (a.1.witnessMask (a.1.rank a.2))) :=
  let raw := WordQuery.id centerWitnessWord
  raw.left.batchLookup (n := fun a : CenterIndex => a.1.p.Q.n) (i := fun a => a.2)
    (record := fun a v => setWord (a.1.witnessMask (a.1.rank v))) raw.right.right

private def availableCenterBit : WordQuery centerWitnessWord
    (fun a => [decide (a.1.rank a.2 ∈ a.1.available)]) :=
  cachedWitnessMask.mapOutput Machine.anyBit (fun a => by
    have h := Machine.runs_anyBit (setWord (a.1.witnessMask (a.1.rank a.2)))
    have hh : (setWord (a.1.witnessMask (a.1.rank a.2))).any id = decide (a.1.rank a.2 ∈ a.1.available) := by
      have hEq : a.1.rank a.2 ∈ a.1.available ↔ (a.1.witnessMask (a.1.rank a.2)).Nonempty := by
        constructor
        · exact a.1.witnessMask_nonempty
        · rintro ⟨e,he⟩
          obtain ⟨he,hL,hR⟩ := mem_filter.mp he
          exact mem_biUnion.mpr ⟨e,he,mem_Ioo.mpr ⟨hL,hR⟩⟩
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,setWord,List.mem_ofFn,id_eq,decide_eq_true_eq]
      constructor
      · rintro ⟨b,⟨e,rfl⟩,he⟩
        exact hEq.mpr ⟨e,of_decide_eq_true he⟩
      · intro he
        obtain ⟨e,he⟩ := hEq.mp he
        exact ⟨true,⟨e,decide_eq_true he⟩,rfl⟩
    rwa [hh] at h)

private def ChainPurchaseInput.centerStep (c : ChainPurchaseInput) (S : Shore c.p.Q) (v : V c.p.Q) : Shore c.p.Q :=
  if c.rank v ∈ c.available ∧ ∀ w ∈ S, ¬ nearTriple (c.rank w) (c.rank v) then insert v S else S

private def ChainPurchaseInput.centerVertices (c : ChainPurchaseInput) : Shore c.p.Q :=
  (List.finRange c.p.Q.n).foldl c.centerStep ∅

private theorem ChainPurchaseInput.centerStep_image (c : ChainPurchaseInput) (S : Shore c.p.Q) (v : V c.p.Q) :
    (c.centerStep S v).image c.rank = addTriple c.available (S.image c.rank) (c.rank v) := by
  have he : (∀ w ∈ S, ¬ nearTriple (c.rank w) (c.rank v)) ↔
      (∀ w ∈ S.image c.rank, ¬ nearTriple w (c.rank v)) := by
    simp only [mem_image]
    exact ⟨fun h w ⟨x,hx,hEq⟩ => hEq ▸ h x hx,fun h w hw => h _ ⟨w,hw,rfl⟩⟩
  simp only [ChainPurchaseInput.centerStep,addTriple,← he]
  split <;> simp only [image_insert]

private theorem ChainPurchaseInput.centerVertices_image (c : ChainPurchaseInput) :
    c.centerVertices.image c.rank = c.centers := by
  have h (xs : List (V c.p.Q)) (S : Shore c.p.Q) :
      (xs.foldl c.centerStep S).image c.rank = (xs.map c.rank).foldl (addTriple c.available) (S.image c.rank) := by
    induction xs generalizing S with
    | nil => rfl
    | cons x xs ih => simp only [List.foldl_cons,List.map_cons,ih,c.centerStep_image]
  simpa only [ChainPurchaseInput.centerVertices,ChainPurchaseInput.centers,ChainPurchaseInput.walkRanks,image_empty] using
    h (List.finRange c.p.Q.n) ∅

private abbrev CenterState := (c : ChainPurchaseInput) × Shore c.p.Q

private def centerStateWord (z : CenterState) : Word :=
  frameWord z.1.witnessWord (setWord z.2)

private abbrev CenterJob := (z : CenterState) × V z.1.p.Q

private def centerJobWord (j : CenterJob) : Word :=
  frameWord (List.replicate j.2.val true) (centerStateWord j.1)

private abbrev CenterPair := (j : CenterJob) × V j.1.1.p.Q

private def centerPairWord (a : CenterPair) : Word :=
  frameWord (List.replicate a.2.val true) (centerJobWord a.1)

private def firstCenter (a : CenterPair) : CenterIndex := ⟨a.1.1.1,a.2⟩
private def secondCenter (a : CenterPair) : CenterIndex := ⟨a.1.1.1,a.1.2⟩

private def addTicks {A : Type} {input : A → Word} {k : A → ℕ}
    (q : WordQuery input (fun a => List.replicate (k a) true)) (n : ℕ) :
    WordQuery input (fun a => List.replicate (k a+n) true) :=
  (q.append (WordQuery.const input (List.replicate n true))).castOutput
    (fun a => List.replicate_append_replicate)

private def nearSelectedBit : WordQuery centerPairWord (fun a =>
    [decide (a.2 ∈ a.1.1.2 ∧ nearTriple (a.1.1.1.rank a.2) (a.1.1.1.rank a.1.2))]) :=
  let raw := WordQuery.id centerPairWord
  let table := raw.right.right.left.left
  let u := (raw.left.pair table).pipe (rankedCenterTicks.reindex firstCenter)
  let v := (raw.right.left.pair table).pipe (rankedCenterTicks.reindex secondCenter)
  let uBefore := u.natValue.compareNat (addTicks v 3).natValue
  let vBefore := v.natValue.compareNat (addTicks u 3).natValue
  let selected := raw.left.maskBit raw.right.right.right
  (selected.andBit (uBefore.andBit vBefore)).castOutput fun a => by
    congr 1
    rw [← Bool.decide_and,← Bool.decide_and]
    apply decide_eq_decide.mpr
    let s := a.1.1.1.rank a.2
    let t := a.1.1.1.rank a.1.2
    change (a.2 ∈ a.1.1.2 ∧ s < t+3 ∧ t < s+3) ↔
      (a.2 ∈ a.1.1.2 ∧ s ≤ t+2 ∧ t ≤ s+2)
    apply and_congr_right
    intro _
    constructor <;> intro h <;> exact ⟨by have := h.1; omega,by have := h.2; omega⟩

private def centerStepQuery : WordQuery centerJobWord
    (fun j => centerStateWord ⟨j.1.1,j.1.1.centerStep j.1.2 j.2⟩) :=
  let raw := WordQuery.id centerJobWord
  let cw := raw.left.pair raw.right.left
  let available := cw.pipe (availableCenterBit.reindex fun j : CenterJob => ⟨j.1.1,j.2⟩)
  let n := raw.right.left.left.pipe (chainVertexWidth.reindex fun j : CenterJob => j.1.1)
  let conflict := (n.pair raw).checkExists (n := fun j => j.1.1.p.Q.n) (dataWord := centerJobWord)
    (p := fun j (w : V j.1.1.p.Q) => w ∈ j.1.2 ∧ nearTriple (j.1.1.rank w) (j.1.1.rank j.2)) nearSelectedBit
  let add := (raw.left.pair raw.right.right).mapOutput Machine.insertMaskBit
    (fun j => Machine.runs_insertMaskBit j.1.2 j.2)
  ((available.andBit conflict.notBit).choose (raw.right.left.pair add) raw.right).castOutput fun j => by
    rw [← decide_not,← Bool.decide_and]
    have h : ¬ (∃ i ∈ j.1.2, nearTriple (j.1.1.rank i) (j.1.1.rank j.2)) ↔
        ∀ w ∈ j.1.2, ¬ nearTriple (j.1.1.rank w) (j.1.1.rank j.2) := by push Not; rfl
    simp only [h,decide_eq_true_eq,ChainPurchaseInput.centerStep,centerStateWord]
    split <;> rfl

private def centerFoldStep : Machine :=
  let state := Machine.keepFrameContext
  let tick := Machine.takeFramePayload.compose Machine.takeUnaryPrefix
  (tick.pairOutput state).compose centerStepQuery.machine

private theorem centerFoldTrace (c : ChainPurchaseInput) (jobs : List (V c.p.Q)) (S : Shore c.p.Q) :
    WidthPreservingWordFold centerFoldStep (centerStateWord ⟨c,S⟩)
      (jobs.map fun v => unaryIndexWord v.val) (centerStateWord ⟨c,jobs.foldl c.centerStep S⟩) := by
  induction jobs generalizing S with
  | nil => exact .nil _
  | cons v jobs ih =>
    let w := centerStateWord ⟨c,S⟩
    let j := unaryIndexWord v.val
    have hTicks := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload w j)
      (by simpa only [j,List.append_nil,unaryIndexWord] using Machine.runs_takeUnaryPrefix v.val [])
    have h := Machine.runs_pairOutput _ _ (frameWord w j) _ _ hTicks (Machine.runs_keepFrameContext w j)
    exact .cons (Machine.runs_compose _ _ _ _ _ h (centerStepQuery.runs ⟨⟨c,S⟩,v⟩))
      (by simp [centerStateWord,frameWord_length,setWord]) (ih _)

private def prepareCenterFold : WordQuery ChainPurchaseInput.witnessWord
    (fun c => frameWord (centerStateWord ⟨c,∅⟩) (wordBatch ((List.finRange c.p.Q.n).map fun v => unaryIndexWord v.val))) :=
  let raw := WordQuery.id ChainPurchaseInput.witnessWord
  let n := raw.left.pipe chainVertexWidth
  let zero := n.mapOutput (output := fun c => setWord (∅ : Shore c.p.Q))
    (Machine.mapWord (fun _ => [false]) []) fun c => by
    simpa [setWord,List.ofFn_const,List.flatMap_replicate] using
      Machine.runs_mapWord (fun _ => [false]) [] (List.replicate c.p.Q.n true)
  let jobs : WordQuery ChainPurchaseInput.witnessWord
      (fun c => wordBatch ((List.finRange c.p.Q.n).map fun v => unaryIndexWord v.val)) :=
    n.mapOutput Machine.listUnaryIndices fun c => by
      have h := Machine.runs_listUnaryIndices c.p.Q.n
      have he : (List.range c.p.Q.n).map unaryIndexWord =
          (List.finRange c.p.Q.n).map (fun v => unaryIndexWord v.val) := by
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp
      rwa [he] at h
  let state : WordQuery ChainPurchaseInput.witnessWord (fun c => centerStateWord ⟨c,∅⟩) := raw.pair zero
  state.pair jobs

private def centerSelection : WordQuery ChainPurchaseInput.witnessWord
    (fun c => centerStateWord ⟨c,c.centerVertices⟩) :=
  prepareCenterFold.mapOutput (Machine.foldWords centerFoldStep) (fun c =>
    Machine.runs_foldWords _ _ _ _ (centerFoldTrace c (List.finRange c.p.Q.n) ∅))

end WeightedECSS.Bank
