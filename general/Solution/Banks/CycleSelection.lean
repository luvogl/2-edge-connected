module

public import Solution.Banks.CycleEncoding
import all Solution.Banks.CycleEncoding
import all Solution.Banks.SeedSearch
import all Solution.Banks.SeedEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Greedily pack vertex-disjoint long quotient cycles. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure CycleState where
  input : SeedData
  unused : Shore input.graph
  bought : Edges input.graph

private def CycleState.word (s : CycleState) : Word :=
  frameWord s.input.word (frameWord (setWord s.unused) (setWord s.bought))

private def CycleState.start (a : SeedData) : CycleState := ⟨a,univ,∅⟩

private def CycleState.residual (s : CycleState) : SeedData :=
  ⟨s.input.graph,s.input.graph.induceEdges s.input.labels s.unused⟩

private def CycleState.add (s : CycleState) (K : Edges s.input.graph) : CycleState :=
  ⟨s.input,s.unused \ s.input.graph.activeVertices K,s.bought ∪ K⟩

private theorem CycleState.add_length (s : CycleState) (K : Edges s.input.graph) :
    (s.add K).word.length = s.word.length := by
  simp only [CycleState.word,CycleState.add,frameWord_length,setWord,List.length_ofFn]

private def residualInput : WordQuery CycleState.word (fun s => s.residual.word) :=
  let raw := WordQuery.id CycleState.word
  let mask := (raw.left.left.pair (raw.left.right.pair raw.right.left)).mapOutput Machine.induceEdgeMask
    (fun s => Machine.runs_induceEdgeMask s.input.graph s.input.labels s.unused)
  raw.left.left.pair mask

private abbrev CycleUpdate := (s : CycleState) × Edges s.input.graph

private def cycleUpdateWord (b : CycleUpdate) : Word :=
  frameWord b.1.word (frameWord (setWord b.2) (setWord (b.1.input.graph.activeVertices b.2)))

private def cycleUpdate : WordQuery cycleUpdateWord (fun b => (b.1.add b.2).word) :=
  let raw := WordQuery.id cycleUpdateWord
  let difference := (raw.left.right.left.pair raw.right.right).mapOutput
    (Machine.zipMasks (fun a b => a && !b)) (fun b => by
      let S := b.1.input.graph.activeVertices b.2
      have h := Machine.runs_zipMasks (fun a b => a && !b) (setWord b.1.unused) (setWord S)
        (by simp only [setWord,List.length_ofFn])
      rwa [zipMasks_setWord (fun a b => a && !b) b.1.unused S (b.1.unused \ S)
        (fun e => by simp only [mem_sdiff,Bool.decide_and,decide_not])] at h)
  let added := (raw.left.right.right.pair raw.right.left).mapOutput (Machine.zipMasks (· || ·)) (fun b => by
    have h := Machine.runs_zipMasks (· || ·) (setWord b.1.bought) (setWord b.2) (by simp only [setWord,List.length_ofFn])
    rwa [zipMasks_setWord (· || ·) b.1.bought b.2 (b.1.bought ∪ b.2) (fun e => by simp only [mem_union,Bool.decide_or])] at h)
  raw.left.left.pair (difference.pair added)

private def cycleAnswer : Machine :=
  let input := Machine.keepFrameContext
  let reply := Machine.takeFramePayload
  let flag := reply.compose Machine.firstBit
  let found := (reply.compose Machine.dropBit).compose encodeCycle.machine
  flag.chooseQuery ((input.pairOutput found).compose cycleUpdate.machine) input

private def advanceCycle : Machine :=
  let find := residualInput.machine.compose seedSearch
  (Machine.identityWord.pairOutput find).compose cycleAnswer

private def cycleTick : Machine := Machine.keepFrameContext.compose advanceCycle

private def cycleCollection (a : SeedData) (U : Shore a.graph) (K : Edges a.graph) : Prop :=
  ∃ W : Finset (Edges a.graph), (W : Set (Edges a.graph)).PairwiseDisjoint a.graph.maskVertices ∧
    K = W.biUnion id ∧ U = (W.biUnion a.graph.maskVertices)ᶜ ∧
    ∀ B ∈ W, ∃ v, ∃ p : (a.graph.simpleMask a.labels).Walk v v,
      p.IsCycle ∧ 4 ≤ p.length ∧ B = a.graph.walkLabels p

private theorem cycleCollection_start (a : SeedData) :
    cycleCollection a (CycleState.start a).unused (CycleState.start a).bought := by
  refine ⟨∅,by simp,by simp [CycleState.start],by simp [CycleState.start],by simp⟩

private theorem cycleCollection_add (s : CycleState) (K : Edges s.input.graph)
    (hs : cycleCollection s.input s.unused s.bought)
    (hActive : s.input.graph.activeVertices K = s.input.graph.maskVertices K)
    (hInside : s.input.graph.maskVertices K ⊆ s.unused)
    (hCycle : ∃ v, ∃ p : (s.input.graph.simpleMask s.input.labels).Walk v v,
      p.IsCycle ∧ 4 ≤ p.length ∧ K = s.input.graph.walkLabels p) :
    cycleCollection s.input (s.add K).unused (s.add K).bought := by
  obtain ⟨W,hDis,hBought,hUnused,hW⟩ := hs
  have he (B : Edges s.input.graph) (hB : B ∈ W) :
      Disjoint (s.input.graph.maskVertices K) (s.input.graph.maskVertices B) := by
    apply disjoint_left.mpr
    intro v hvK hvB
    have h := hInside hvK
    rw [hUnused,mem_compl] at h
    exact h (mem_biUnion.mpr ⟨B,hB,hvB⟩)
  refine ⟨insert K W,?_,?_,?_,?_⟩
  · intro U hU V hV hEq
    change U ∈ insert K W at hU
    change V ∈ insert K W at hV
    rcases mem_insert.mp hU with hU' | hU' <;> rcases mem_insert.mp hV with hV' | hV'
    · exact (hEq (hU'.trans hV'.symm)).elim
    · exact hU'.symm ▸ he V hV'
    · exact hV'.symm ▸ (he U hU').symm
    · exact hDis hU' hV' hEq
  · simp only [CycleState.add,hBought,biUnion_insert,id_eq,union_comm]
  · simp only [CycleState.add,hActive,hUnused,biUnion_insert]
    ext v
    simp only [mem_sdiff,mem_compl,mem_union,not_or]
    tauto
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact hCycle
    · exact hW B hB

private theorem runs_advanceCycle (s : CycleState)
    (hA : Set.InjOn s.input.graph.unorderedEnds (s.input.labels : Set (E s.input.graph)))
    (hLoop : ∀ e ∈ s.input.labels, (s.input.graph.ends e).1 ≠ (s.input.graph.ends e).2)
    (hs : cycleCollection s.input s.unused s.bought) :
    (advanceCycle.runs s.word s.word ∧ NoLongCycles (s.input.graph.simpleMask s.residual.labels)) ∨
    ∃ K : Edges s.input.graph, advanceCycle.runs s.word (s.add K).word ∧
      (s.add K).unused.card < s.unused.card ∧ cycleCollection s.input (s.add K).unused (s.add K).bought := by
  rcases runs_seedSearch s.residual with ⟨hRun,hNone⟩ | ⟨p,hp,hValid,hRun⟩
  · have hReply := Machine.runs_compose _ _ _ _ _ (residualInput.runs s) hRun
    have hArgs := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord s.word) hReply
    have hFlag := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload s.word [false]) (Machine.runs_firstBit false [])
    exact Or.inl ⟨Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_chooseQuery _ _ _ hFlag (by simp)
      (fun _ => Machine.runs_keepFrameContext s.word [false])),hNone⟩
  · let Q := s.input.graph
    let A := s.input.labels
    let B := s.residual.labels
    have hB : B ⊆ A := filter_subset _ _
    have hBLoop : ∀ e ∈ B, (Q.ends e).1 ≠ (Q.ends e).2 := fun e he => hLoop e (hB he)
    have hBInj := hA.mono hB
    obtain ⟨a,b,c,d,heq⟩ : ∃ a b c d : V Q, p = ⟨s.residual,a,b,c,d⟩ := by
      cases p with
      | mk data a b c d =>
        dsimp only at hp
        subst data
        exact ⟨a,b,c,d,rfl⟩
    subst p
    let p : SeedInput := ⟨s.residual,a,b,c,d⟩
    have hS : Q.bankSeed B a b c d := hValid
    let K := Q.seedCycleMask B a b c d
    have hSizes := Q.seed_cycle_sizes B hBInj hBLoop hS
    obtain ⟨hK,hCard,hLong⟩ := hSizes
    have hActive := Q.activeVertices_eq_maskVertices K (fun e he => hBLoop e (hK he))
    have hInside : Q.maskVertices K ⊆ s.unused := by
      intro v hv
      obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
      have hh := (mem_filter.mp (hK he)).2
      rcases mem_insert.mp hv with rfl | hv
      · exact hh.1
      · exact mem_singleton.mp hv ▸ hh.2
    have hPos : (Q.activeVertices K).Nonempty := by
      rw [hActive,← card_pos,← hCard]
      omega
    have hDrop : (s.add K).unused.card < s.unused.card := by
      change (s.unused \ Q.activeVertices K).card < s.unused.card
      rw [card_sdiff_of_subset (hActive.symm ▸ hInside)]
      have hh := card_pos.mpr hPos
      have hle := card_le_card hInside
      rw [← hActive] at hle
      omega
    have hCyc : ∃ v, ∃ cycle : (Q.simpleMask A).Walk v v,
        cycle.IsCycle ∧ 4 ≤ cycle.length ∧ K = Q.walkLabels cycle := by
      obtain ⟨q,hq,hL,hEq⟩ := Q.seed_cycle B hBInj hBLoop hS
      have hLe : Q.simpleMask B ≤ Q.simpleMask A := by
        rintro u v ⟨hn,e,he,hEnds⟩
        exact ⟨hn,e,hB he,hEnds⟩
      exact ⟨a,q.mapLe hLe,hq.mapLe hLe,by simpa only [SimpleGraph.Walk.length_mapLe] using hL,
        hEq.trans (Q.walkLabels_mapLe hB hA q hLe).symm⟩
    have hReply := Machine.runs_compose _ _ _ _ _ (residualInput.runs s) hRun
    have hArgs := Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord s.word) hReply
    let reply := true :: p.word
    have hR := Machine.runs_takeFramePayload s.word reply
    have hFlag := Machine.runs_compose _ _ _ _ _ hR (Machine.runs_firstBit true p.word)
    have hOut := Machine.runs_compose _ _ _ _ _
      (Machine.runs_compose _ _ _ _ _ hR (Machine.runs_dropBit true p.word)) (encodeCycle.runs p)
    have hUpd := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
      (Machine.runs_keepFrameContext s.word reply) hOut) (cycleUpdate.runs ⟨s,K⟩)
    exact Or.inr ⟨K,Machine.runs_compose _ _ _ _ _ hArgs
      (Machine.runs_chooseQuery _ _ _ hFlag (fun _ => hUpd) (by simp)),hDrop,
      cycleCollection_add s K hs hActive hInside hCyc⟩

private theorem zero_cycle_residual (s : CycleState) (h : s.unused.card = 0) :
    NoLongCycles (s.input.graph.simpleMask s.residual.labels) := by
  have hEmpty := card_eq_zero.mp h
  have hB : s.residual.labels = ∅ := by simp [CycleState.residual,Graph.induceEdges,hEmpty] <;> rfl
  unfold NoLongCycles
  rw [hB]
  intro v p hp
  cases p with
  | nil => simp
  | cons h _ => obtain ⟨_,e,he,_⟩ := h; exact (notMem_empty e he).elim

private theorem cycleTrace (k : ℕ) (s : CycleState) (hk : s.unused.card ≤ k)
    (hA : Set.InjOn s.input.graph.unorderedEnds (s.input.labels : Set (E s.input.graph)))
    (hLoop : ∀ e ∈ s.input.labels, (s.input.graph.ends e).1 ≠ (s.input.graph.ends e).2)
    (hs : cycleCollection s.input s.unused s.bought) :
    ∃ t : CycleState, t.input = s.input ∧ cycleCollection t.input t.unused t.bought ∧
      NoLongCycles (t.input.graph.simpleMask t.residual.labels) ∧
      WidthPreservingWordFold cycleTick s.word (List.replicate k []) t.word := by
  induction k generalizing s with
  | zero =>
    exact ⟨s,rfl,hs,zero_cycle_residual s (Nat.eq_zero_of_le_zero hk),.nil _⟩
  | succ k ih =>
    rcases runs_advanceCycle s hA hLoop hs with ⟨hRun,hDone⟩ | ⟨K,hRun,hDrop,hColl⟩
    · have hStep := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext s.word []) hRun
      have hAll (i : ℕ) : WidthPreservingWordFold cycleTick s.word (List.replicate i []) s.word := by
        induction i with
        | zero => exact .nil _
        | succ i ih => exact .cons hStep rfl ih
      exact ⟨s,rfl,hs,hDone,hAll _⟩
    · let q := s.add K
      have hq : q.unused.card ≤ k := by
        change (s.add K).unused.card ≤ k
        omega
      obtain ⟨t,ht,hColl',hDone,hRuns⟩ := ih q hq hA hLoop hColl
      have hStep := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext s.word []) hRun
      exact ⟨t,ht,hColl',hDone,.cons hStep (s.add_length K).symm hRuns⟩

set_option maxHeartbeats 800000 in
private def packCyclesInput : WordQuery SeedData.word
    (fun a => frameWord (CycleState.start a).word (wordBatch (List.replicate a.graph.n []))) :=
  let raw := WordQuery.id SeedData.word
  let full := seedVertexTicks.castOutput (right := fun a => setWord (univ : Shore a.graph)) (fun a => by
    simp [setWord,List.ofFn_const])
  let zero := raw.right.mapOutput (Machine.mapWord (fun _ => [false]) []) (output := fun a => setWord (∅ : Edges a.graph))
    (fun a => by simpa only [List.append_nil,← List.map_eq_flatMap,List.map_const',setWord,List.length_ofFn,
      notMem_empty,decide_false,List.ofFn_const] using Machine.runs_mapWord (fun _ => [false]) [] (setWord a.labels))
  let state := (raw.pair (full.pair zero)).castOutput
    (right := fun a => (CycleState.start a).word) (fun _ => rfl)
  let jobs := seedVertexTicks.mapOutput (Machine.mapWord (fun _ => [false]) []) (output := fun a =>
      wordBatch (List.replicate a.graph.n [])) (fun a => by
    simpa only [List.append_nil,List.flatMap_def,List.map_replicate,List.flatten_replicate_singleton,wordBatch,
      batchEntryWord,List.length_nil,List.replicate_zero,List.nil_append] using
      Machine.runs_mapWord (fun _ => [false]) [] (List.replicate a.graph.n true))
  state.pair jobs

private def packCycles : Machine := packCyclesInput.machine.compose (Machine.foldWords cycleTick)

private theorem runs_packCycles (a : SeedData)
    (hA : Set.InjOn a.graph.unorderedEnds (a.labels : Set (E a.graph)))
    (hLoop : ∀ e ∈ a.labels, (a.graph.ends e).1 ≠ (a.graph.ends e).2) :
    ∃ s : CycleState, s.input = a ∧ packCycles.runs a.word s.word ∧
      cycleCollection s.input s.unused s.bought ∧ NoLongCycles (s.input.graph.simpleMask s.residual.labels) := by
  let start := CycleState.start a
  have hL : start.unused.card ≤ a.graph.n := by simp [start,CycleState.start]
  obtain ⟨s,hs,hColl,hNone,hTrace⟩ := cycleTrace a.graph.n start hL hA hLoop (cycleCollection_start a)
  exact ⟨s,hs,Machine.runs_compose _ _ _ _ _ (packCyclesInput.runs a)
    (Machine.runs_foldWords _ _ _ _ hTrace),hColl,hNone⟩

end WeightedECSS.Bank
