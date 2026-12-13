module

public import Solution.Rounding.CheapRound
import Solution.Machines.BatchLength
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Solution.ThinSets.Ratio

/-! Iterate the cheap-tree purchases with fixed label masks and shrinking references. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph

structure GreedyInput where
  G : Graph
  u : ℚ
  guide : Guide G
  T : Edges G
  r : V G
  tree : G.treeFor T

namespace GreedyInput

@[expose] def treePrefix (a : GreedyInput) : Word := graphWord a.G ++ setWord a.T ++ natWord a.r.val

@[expose] def tickWord (a : GreedyInput) : Word := frameWord (ratWord a.u) (frameWord (vectorWord a.guide) a.treePrefix)

private def state {G : Graph} (rejected : Bool) (bought : Edges G) (U : Finset (Edges G)) : Word :=
  rejected :: frameWord (setWord bought) (wordBatch (familyMasks U))

private lemma familyMasks_wireLength (G : Graph) (U : Finset (Edges G)) :
    (wordBatch (familyMasks U)).length = U.card * (2*G.m+1) := by
  let xs := familyMasks U
  have hw : ∀ w ∈ xs, w.length = G.m := familyMasks_width U
  have h (ys : List Word) (hy : ∀ w ∈ ys, w.length = G.m) :
      (wordBatch ys).length = ys.length * (2*G.m+1) := by
    induction ys with
    | nil => simp only [wordBatch,List.flatMap_nil,List.length_nil,zero_mul]
    | cons w ws ih =>
      simp only [wordBatch,List.flatMap_cons,List.length_append,batch_entry_word_length,List.length_cons] at *
      rw [hy _ (List.mem_cons_self ..),ih (fun v hv => hy v (List.mem_cons_of_mem _ hv))]
      simp only [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  exact (h xs hw).trans (congrArg (· * (2*G.m+1)) (familyMasks_length _))

private lemma stateLength (G : Graph) (b : Bool) (H : Edges G) (U : Finset (Edges G)) :
    (state b H U).length = 2*G.m+2 + U.card * (2*G.m+1) := by
  rw [state,List.length_cons,frameWord_length,familyMasks_wireLength]
  simp only [setWord,List.length_ofFn]
  omega

private abbrev Tick := (a : GreedyInput) × (Bool × Edges a.G × Finset (Edges a.G))

private def tickInput (x : Tick) : Word := frameWord (state x.2.1 x.2.2.1 x.2.2.2) x.1.tickWord

private def savedState : WordQuery tickInput (fun x => state x.2.1 x.2.2.1 x.2.2.2) :=
  (WordQuery.id tickInput).left

private def savedFields : WordQuery tickInput (fun x => frameWord (setWord x.2.2.1) (wordBatch (familyMasks x.2.2.2))) :=
  savedState.mapOutput Machine.dropBit fun _ => Machine.runs_dropBit _ _

private def finished : WordQuery tickInput (fun x => [x.2.1 || decide (x.2.2.2 = ∅)]) :=
  let rejected := savedState.mapOutput Machine.firstBit fun x => Machine.runs_firstBit _ _
  let nonempty := savedFields.right.mapOutput (Machine.batchUnaryLength.compose Machine.anyBit) fun x => by
    have hsize := Machine.runs_batchUnaryLength (familyMasks x.2.2.2)
    have hbits := Machine.runs_anyBit (List.replicate (familyMasks x.2.2.2).length true)
    have he : (List.replicate (familyMasks x.2.2.2).length true).any id = decide (x.2.2.2.Nonempty) := by
      cases h : x.2.2.2.eq_empty_or_nonempty with
      | inl hz => simp [familyMasks_length,hz]
      | inr hn =>
        rw [familyMasks_length]
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hn).ne'
        simp only [hk,List.replicate_succ,List.any_cons,id_eq,Bool.true_or,decide_eq_true hn]
    rw [he] at hbits
    exact Machine.runs_compose _ _ _ _ _ hsize hbits
  (rejected.orBit nonempty.notBit).castOutput fun x => by
    by_cases hn : x.2.2.2.Nonempty
    · simp only [decide_eq_true hn,Bool.not_true,decide_eq_false hn.ne_empty]
    · simp only [decide_eq_false hn,Bool.not_false,decide_eq_true (not_nonempty_iff_eq_empty.mp hn)]

private def stepInput : WordQuery tickInput (fun x =>
    frameWord (ratWord x.1.u) (frameWord (vectorWord x.1.guide) (x.1.treePrefix ++ familyWord x.2.2.2))) :=
  let dataWord := (WordQuery.id tickInput).right
  let family := savedFields.right.mapOutput Machine.unframeFamily fun x => Machine.runs_unframeFamily x.1.G _
  dataWord.left.pair (dataWord.right.left.pair (dataWord.right.right.append family))

private def rejectTick : Machine :=
  let old := Machine.takeFramePayload.compose savedFields.machine
  (Machine.constantWord [true]).concatOutput old

private def acceptTick : Machine :=
  let fields := Machine.keepFrameContext.compose Machine.dropBit
  let old := Machine.takeFramePayload.compose savedFields.machine
  let bought := fields.compose Machine.keepFrameContext
  let prev := old.compose Machine.keepFrameContext
  let total := (prev.pairOutput bought).compose (Machine.zipMasks (· || ·))
  let remaining := fields.compose Machine.takeFramePayload
  (Machine.constantWord [false]).concatOutput (total.pairOutput remaining)

private def recordStep : Machine :=
  let rejected := Machine.keepFrameContext.compose Machine.firstBit
  rejected.chooseQuery rejectTick acceptTick

private def tick (K : ℚ) : Machine :=
  let step := stepInput.machine.compose (GreedyRound.cheapStep K)
  finished.machine.chooseQuery savedState.machine ((step.pairOutput Machine.identityWord).compose recordStep)

private lemma runs_tick_finished (K : ℚ) (a : GreedyInput) (b : Bool) (H : Edges a.G) (U : Finset (Edges a.G))
    (h : b = true ∨ U = ∅) : (tick K).runs (frameWord (state b H U) a.tickWord) (state b H U) := by
  let x : Tick := ⟨a,b,H,U⟩
  have ht := finished.runs x
  have hTrue : (b || decide (U = ∅)) = true := by
    rcases h with rfl | h
    · rfl
    · simp only [h,decide_true,Bool.or_true]
  change finished.machine.runs (tickInput x) [b || decide (U = ∅)] at ht
  rw [hTrue] at ht
  exact Machine.runs_chooseQuery _ _ _ ht (fun _ => savedState.runs x) (by simp)

private lemma runs_record_rejection (a : GreedyInput) (H : Edges a.G) (U : Finset (Edges a.G)) :
    recordStep.runs (frameWord [true] (frameWord (state false H U) a.tickWord)) (state true H U) := by
  let x : Tick := ⟨a,false,H,U⟩
  let w := frameWord [true] (tickInput x)
  have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext [true] (tickInput x))
    (Machine.runs_firstBit true [])
  have ho := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload [true] (tickInput x)) (savedFields.runs x)
  have h := Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w [true]) ho
  exact Machine.runs_chooseQuery _ _ _ ht (fun _ => h) (by simp)

private lemma runs_record_purchase (a : GreedyInput) (H J : Edges a.G) (U W : Finset (Edges a.G)) :
    recordStep.runs (frameWord (state false J W) (frameWord (state false H U) a.tickWord)) (state false (H ∪ J) W) := by
  let x : Tick := ⟨a,false,H,U⟩
  let q := state false J W
  let w := frameWord q (tickInput x)
  have hq := Machine.runs_keepFrameContext q (tickInput x)
  have ht := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_firstBit false _)
  have hr := Machine.runs_compose _ _ _ _ _ hq (Machine.runs_dropBit false _)
  have hJ := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext (setWord J) (wordBatch (familyMasks W)))
  have hW := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload (setWord J) (wordBatch (familyMasks W)))
  have ho := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload q (tickInput x)) (savedFields.runs x)
  have hH := Machine.runs_compose _ _ _ _ _ ho (Machine.runs_keepFrameContext (setWord H) (wordBatch (familyMasks U)))
  have hu := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hH hJ)
    (Machine.runs_zipMasks (· || ·) (setWord H) (setWord J) (by simp only [setWord,List.length_ofFn]))
  rw [zipMasks_setWord (· || ·) H J (H ∪ J) (fun e => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,mem_union])] at hu
  have hs := Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w [false])
    (Machine.runs_pairOutput _ _ w _ _ hu hW)
  exact Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => hs)

private lemma tick_from_step (K : ℚ) (a : GreedyInput) (H : Edges a.G) (U : Finset (Edges a.G)) (hU : U.Nonempty)
    {result final : Word} (hStep : (GreedyRound.cheapStep K).runs (frameWord (ratWord a.u) (frameWord (vectorWord a.guide) (a.treePrefix ++ familyWord U))) result)
    (hRecord : recordStep.runs (frameWord result (frameWord (state false H U) a.tickWord)) final) :
    (tick K).runs (frameWord (state false H U) a.tickWord) final := by
  let x : Tick := ⟨a,false,H,U⟩
  have ht := finished.runs x
  change finished.machine.runs (tickInput x) [false || decide (U = ∅)] at ht
  simp only [decide_eq_false hU.ne_empty,Bool.or_self] at ht
  have hs := Machine.runs_compose _ _ _ _ _ (stepInput.runs x) hStep
  have hf := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ (tickInput x) _ _ hs
    (Machine.runs_identityWord (tickInput x))) hRecord
  exact Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => hf)

private def finalSpec {G : Graph} (H : Edges G) (out : Sum (Finset (Edges G)) (Edges G)) (w : Word) : Prop :=
  match out with
  | .inl U => ∃ acc : Edges G, w = state true acc U
  | .inr J => w = state false (H ∪ J) ∅

private lemma stable_trace (K : ℚ) (a : GreedyInput) (b : Bool) (H : Edges a.G) (U : Finset (Edges a.G))
    (h : b = true ∨ U = ∅) (n : ℕ) :
    NonincreasingWordFold (tick K) (state b H U) (List.replicate n a.tickWord) (state b H U) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (runs_tick_finished K a b H U h) le_rfl ih

private lemma greedy_trace (K : ℚ) (hK : 0 < K) (hK' : K ≤ 1/100) (a : GreedyInput) (n : ℕ) (U : Finset (Edges a.G))
    (hU : U.Nonempty → a.G.reference a.T a.r U) (hn : U.card ≤ n) (H : Edges a.G) :
    ∃ out final, CheapRun a.G K (realPoint a.guide) a.u a.T U out ∧ finalSpec H out final ∧
      NonincreasingWordFold (tick K) (state false H U) (List.replicate n a.tickWord) final := by
  induction n generalizing U H with
  | zero =>
    have hEmpty := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst U
    exact ⟨.inr ∅,state false H ∅,.empty,by simp [finalSpec],.nil _⟩
  | succ n ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨.inr ∅,state false H ∅,.empty,by simp [finalSpec],stable_trace K a false H ∅ (Or.inr rfl) _⟩
    let thin : ThinInput := ⟨a.G,a.T,a.r,U,a.tree,hU hne⟩
    let round : GreedyRound := ⟨thin,a.guide⟩
    rcases GreedyRound.runs_cheapStep K a.u hK hK' round with
      ⟨hBad,hRun⟩ | ⟨buy,hWeight,hBuy,hRun⟩ | ⟨C,buy,hWeight,hRow,hC,hEq,hBuy,hRun⟩
    · have hTick := tick_from_step K a H U hne hRun (runs_record_rejection a H U)
      refine ⟨.inl U,state true H U,.reject hne hBad,⟨H,rfl⟩,?_⟩
      rw [List.replicate_succ]
      exact .cons hTick (by rw [stateLength,stateLength]) (stable_trace K a true H U (Or.inl rfl) n)
    · let J := U.image buy
      have hRecord := runs_record_purchase a H J U ∅
      have hEmpty : wordBatch (familyMasks (∅ : Finset (Edges a.G))) = [] := by
        simp [wordBatch,familyMasks]
      have hr : state false J ∅ = false :: frameWord (setWord J) [] := by simp only [state,hEmpty]
      rw [hr] at hRecord
      have hTick := tick_from_step K a H U hne hRun hRecord
      refine ⟨.inr J,state false (H ∪ J) ∅,.finish buy hWeight hBuy,rfl,?_⟩
      rw [List.replicate_succ]
      exact .cons hTick (by rw [stateLength,stateLength]; simp)
        (stable_trace K a false (H ∪ J) ∅ (Or.inr rfl) n)
    · let J := C.image buy
      let W := U \ a.G.drop U C
      have hDecrease : W.card < U.card := a.G.cheap_remaining_lt hC
      have hW (hnW : W.Nonempty) : a.G.reference a.T a.r W := a.G.cheap_reference_subset (hU hne) sdiff_subset hnW
      obtain ⟨out,final,hGreedy,hFinal,hTrace⟩ := ih W hW (by omega) (H ∪ J)
      have hTick := tick_from_step K a H U hne hRun (runs_record_purchase a H J U W)
      refine ⟨out.map id (fun A => A ∪ J),final,.buy buy hWeight hRow hC hEq hBuy hGreedy,?_,?_⟩
      · cases out with
        | inl W => exact hFinal
        | inr A => simpa only [finalSpec,Sum.map_inr,union_assoc,union_comm,union_left_comm] using hFinal
      · rw [List.replicate_succ]
        exact .cons hTick (by
          rw [stateLength,stateLength]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hDecrease.le) _) hTrace

def setupWord (x : (a : GreedyInput) × Finset (Edges a.G)) : Word := frameWord x.1.tickWord (familyWord x.2)

private def setup (x : (a : GreedyInput) × Finset (Edges a.G)) : Word :=
  frameWord (state false (∅ : Edges x.1.G) x.2) (wordBatch (List.replicate x.1.G.m x.1.tickWord))

private def prepare : Machine :=
  let guide := Machine.keepFrameContext
  let family := Machine.takeFramePayload
  let width := ((guide.compose Machine.takeFramePayload).compose Machine.takeFramePayload).compose Machine.edgeCount
  let empty := width.compose (Machine.mapWord (fun _ => [false]) [])
  let refs := (width.pairOutput family).compose Machine.frameFamily
  let initial := (Machine.constantWord [false]).concatOutput (empty.pairOutput refs)
  let jobs := (width.pairOutput (guide.compose Machine.frameEntry)).compose Machine.repeatWord
  initial.pairOutput jobs

private lemma runs_prepare (a : GreedyInput) (U : Finset (Edges a.G)) (hU : U.Nonempty)
    (hRef : a.G.reference a.T a.r U) : prepare.runs (setupWord ⟨a,U⟩) (setup ⟨a,U⟩) := by
  let w := setupWord ⟨a,U⟩
  have hTick := Machine.runs_keepFrameContext a.tickWord (familyWord U)
  have hFamily := Machine.runs_takeFramePayload a.tickWord (familyWord U)
  have hG := Machine.runs_compose _ _ _ _ _ hTick (Machine.runs_takeFramePayload (ratWord a.u) (frameWord (vectorWord a.guide) a.treePrefix))
  have hGraph := Machine.runs_compose _ _ _ _ _ hG (Machine.runs_takeFramePayload (vectorWord a.guide) a.treePrefix)
  have hM := Machine.runs_compose _ _ _ _ _ hGraph (by
    simpa only [treePrefix,List.append_assoc] using Machine.runs_edgeCount a.G (setWord a.T ++ natWord a.r.val))
  have hZero := Machine.runs_mapWord (fun _ => [false]) [] (List.replicate a.G.m true)
  have hZeros : (Machine.mapWord (fun _ => [false]) []).runs (List.replicate a.G.m true) (setWord (∅ : Edges a.G)) := by
    simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const] using hZero
  have hEmpty := Machine.runs_compose _ _ _ _ _ hM hZeros
  have hm : 0 < a.G.m := (card_pos.mpr hU).trans_le (a.G.reference_card_le_edges hRef)
  have hRefs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hM hFamily)
    (Machine.runs_frameFamily a.G hm U)
  have hInitial := Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w [false])
    (Machine.runs_pairOutput _ _ w _ _ hEmpty hRefs)
  have hJob := Machine.runs_compose _ _ _ _ _ hTick (Machine.runs_frameEntry a.tickWord)
  have hEntry : frameWord a.tickWord [] = batchEntryWord a.tickWord := by simp only [frameWord,batchEntryWord,List.append_nil]
  rw [hEntry] at hJob
  have hJobs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hM hJob)
    (Machine.runs_repeatWord a.G.m (batchEntryWord a.tickWord))
  have hEq : (List.replicate a.G.m (batchEntryWord a.tickWord)).flatten = wordBatch (List.replicate a.G.m a.tickWord) := by
    simp only [wordBatch,List.flatMap_def,List.map_replicate]
  rw [hEq] at hJobs
  exact Machine.runs_pairOutput _ _ w _ _ hInitial hJobs

private def finish : Machine :=
  let flag := Machine.firstBit
  let fields := Machine.dropBit
  let fail := (Machine.constantWord [true]).concatOutput
    ((fields.compose Machine.takeFramePayload).compose Machine.unframeFamily)
  let pass := (Machine.constantWord [false]).concatOutput (fields.compose Machine.keepFrameContext)
  flag.chooseQuery fail pass

@[expose] def output {G : Graph} : Sum (Finset (Edges G)) (Edges G) → Word
  | .inl U => true :: familyWord U
  | .inr H => false :: setWord H

private lemma runs_finish (G : Graph) (out : Sum (Finset (Edges G)) (Edges G)) {w : Word}
    (h : finalSpec (∅ : Edges G) out w) : finish.runs w (output out) := by
  cases out with
  | inl U =>
    obtain ⟨H,rfl⟩ := h
    have hDrop := Machine.runs_dropBit true (frameWord (setWord H) (wordBatch (familyMasks U)))
    have hPayload := Machine.runs_compose _ _ _ _ _ hDrop (Machine.runs_takeFramePayload (setWord H) (wordBatch (familyMasks U)))
    have hU := Machine.runs_compose _ _ _ _ _ hPayload (Machine.runs_unframeFamily G U)
    exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit true _) (fun _ => Machine.runs_concatOutput _ _ _ _ _
      (Machine.runs_constantWord _ [true]) hU) (by simp)
  | inr H =>
    have he : w = state false H ∅ := by simpa only [finalSpec,empty_union] using h
    rw [he]
    have hH := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropBit false _)
      (Machine.runs_keepFrameContext (setWord H) (wordBatch (familyMasks (∅ : Finset (Edges G)))))
    exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit false _) (by simp) (fun _ => Machine.runs_concatOutput _ _ _ _ _
      (Machine.runs_constantWord _ [false]) hH)

/-- Input is the framed guide and tree prefix, followed by a framed reference family. -/
def run (K : ℚ) : Machine := (prepare.compose (Machine.foldWords (tick K))).compose finish

theorem runs_greedy (K : ℚ) (hK : 0 < K) (hK' : K ≤ 1/100) (a : GreedyInput) (U : Finset (Edges a.G))
    (hU : a.G.reference a.T a.r U) :
    ∃ out, CheapRun a.G K (realPoint a.guide) a.u a.T U out ∧
      (run K).runs (frameWord a.tickWord (familyWord U)) (output out) := by
  obtain ⟨out,final,hRun,hFinal,hTrace⟩ := greedy_trace K hK hK' a a.G.m U (fun _ => hU)
    (a.G.reference_card_le_edges hU) ∅
  exact ⟨out,hRun,Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (runs_prepare a U hU.1 hU) (Machine.runs_foldWords_nonincreasing _ _ _ _ hTrace))
    (runs_finish a.G out hFinal)⟩

end GreedyInput
end WeightedECSS
