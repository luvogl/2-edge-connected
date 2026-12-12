module

public import Solution.Rounding.Oracle
public import Solution.Rounding.OracleSeparators
public import Solution.Rounding.SearchGuideEncoding
import Solution.Graph.CutMaskEncoding
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.FiniteLookup
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Produce a purchase or a unary counter update for the feasibility search. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

private abbrev MaskInput := (a : OracleInput) × Edges a.G

private def maskInput (x : MaskInput) : Word := frameWord (List.replicate x.1.G.m true) (setWord x.2)

private def zeroMask : WordQuery maskInput (fun x => setWord (∅ : Edges x.1.G)) :=
  (WordQuery.id maskInput).left.mapOutput (Machine.mapWord (fun _ => [false]) []) fun x => by
    simpa only [← List.map_eq_flatMap,List.map_replicate,List.append_nil,setWord,notMem_empty,decide_false,List.ofFn_const]
      using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate x.1.G.m true)

private def unitUpdate : WordQuery maskInput (fun x => false :: (Correction.units x.2).word) :=
  (WordQuery.const maskInput [false]).append ((WordQuery.id maskInput).right.append (zeroMask.append zeroMask)) |>.castOutput
    fun _ => by simp only [Correction.word,Correction.units,List.append_assoc,List.singleton_append]

private def positiveUpdate : WordQuery maskInput (fun x => false :: (Correction.prices x.2).word) :=
  (WordQuery.const maskInput [false]).append (zeroMask.append ((WordQuery.id maskInput).right.append zeroMask)) |>.castOutput
    fun _ => by simp only [Correction.word,Correction.prices,List.append_assoc,List.singleton_append]

private def negativeUpdate : WordQuery maskInput (fun x => false :: (Correction.negative x.2).word) :=
  (WordQuery.const maskInput [false]).append (zeroMask.append (zeroMask.append (WordQuery.id maskInput).right)) |>.castOutput
    fun _ => by simp only [Correction.word,Correction.negative,List.append_assoc,List.singleton_append]

private def lowerUpdate : WordQuery word (fun a => false :: (Correction.units a.negativeCoords).word) :=
  (edgeSize.pair negativeMask).pipe (unitUpdate.reindex (fun a : OracleInput => (⟨a,a.negativeCoords⟩ : MaskInput)))

private def budgetUpdate : WordQuery word (fun a => false :: (Correction.negative a.G.links).word) :=
  (edgeSize.pair linksMask).pipe (negativeUpdate.reindex (fun a : OracleInput => (⟨a,a.G.links⟩ : MaskInput)))

private def lowerTest : WordQuery word (fun a => [decide a.negativeCoords.Nonempty]) :=
  negativeMask.mapOutput Machine.anyBit fun a => by
    have hEq : (setWord a.negativeCoords).any id = decide a.negativeCoords.Nonempty := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      simp [setWord,Finset.Nonempty]
    rw [← hEq]
    exact Machine.runs_anyBit _

private abbrev CutReply := (a : OracleInput) × Shore a.G

private def cutReplyData (x : CutReply) : Word := frameWord (setWord x.2) x.1.word

private def cutUpdate : WordQuery cutReplyData (fun x => false ::
    (Correction.units (Correction.unsaturated (realPoint x.1.guide) (x.1.G.cut x.1.G.links x.2))).word) :=
  let f := WordQuery.id cutReplyData
  let graph := f.right.pipe (graph.reindex Sigma.fst)
  let cut := (graph.pair f.left).mapOutput Machine.graphCutLinks fun x => Machine.runs_graphCutLinks x.1.G x.2
  let active := cut.intersectMask (f.right.pipe (unsaturatedMask.reindex Sigma.fst))
  let width := f.right.pipe (edgeSize.reindex Sigma.fst)
  ((width.pair active).pipe (unitUpdate.reindex (fun x : CutReply =>
    (⟨x.1,x.1.G.cut x.1.G.links x.2 ∩ x.1.unsaturatedCoords⟩ : MaskInput)))).castOutput fun x => by
      simp only [Function.comp_apply,intersect_unsaturated]

private abbrev ThinReply := (a : OracleInput) × (Edges a.G × V a.G × Finset (Edges a.G))

private def thinData (x : ThinReply) : Word :=
  frameWord (setWord x.2.1 ++ natWord x.2.2.1.val ++ familyWord x.2.2.2) x.1.word

private def thinUpdate : WordQuery thinData (fun x => false ::
    (Correction.prices (Correction.unsaturated (realPoint x.1.guide) (x.1.G.links \ x.2.1))).word) :=
  let f := WordQuery.id thinData
  let width := f.right.pipe (edgeSize.reindex Sigma.fst)
  let T : WordQuery thinData (fun x => setWord x.2.1) := (width.pair f.left).mapOutput Machine.takeCountedPrefix fun x => by
    simpa only [setWord,List.length_ofFn,List.append_assoc,Function.comp_apply] using
      Machine.runs_takeCountedPrefix (setWord x.2.1) (natWord x.2.2.1.val ++ familyWord x.2.2.2)
  let links := f.right.pipe (linksMask.reindex Sigma.fst)
  let active := (links.subtractMask T).intersectMask (f.right.pipe (unsaturatedMask.reindex Sigma.fst))
  ((width.pair active).pipe (positiveUpdate.reindex (fun x : ThinReply =>
    (⟨x.1,(x.1.G.links \ x.2.1) ∩ x.1.unsaturatedCoords⟩ : MaskInput)))).castOutput fun x => by
      simp only [Function.comp_apply,intersect_unsaturated]

private abbrev EncodedReply := (a : OracleInput) × a.G.Reply

private def replyInput (x : EncodedReply) : Word := frameWord (x.2.word x.1.G) x.1.word

private def replyTag {G : Graph} : G.Reply → ℕ
  | .base (.cut _) => 0
  | .base (.lower _) => 1
  | .base (.upper _) => 2
  | .budget => 3
  | .thin .. => 4
  | .buy _ => 5

private def replyBody {G : Graph} : G.Reply → Word
  | .base (.cut S) => setWord S
  | .base (.lower e) => natWord e.val
  | .base (.upper e) => natWord e.val
  | .budget => []
  | .thin T r U => setWord T ++ natWord r.val ++ familyWord U
  | .buy H => setWord H

private lemma reply_word_eq {G : Graph} (r : G.Reply) : r.word G = natWord (replyTag r) ++ replyBody r := by
  cases r with
  | base row => cases row <;> rfl
  | budget => simp only [Reply.word,replyTag,replyBody,List.append_nil]
  | thin => simp only [Reply.word,replyTag,replyBody,List.append_assoc]
  | buy => rfl

private def decodedTag : WordQuery replyInput (fun x => natWord (replyTag x.2)) :=
  (WordQuery.id replyInput).left.mapOutput Machine.readNatWord fun x =>
    reply_word_eq x.2 ▸ Machine.runs_readNatWord (replyTag x.2) (replyBody x.2)

private def decodedBody : WordQuery replyInput (fun x => replyBody x.2) :=
  (WordQuery.id replyInput).left.mapOutput Machine.dropNatWord fun x =>
    reply_word_eq x.2 ▸ Machine.runs_dropNatWord (replyTag x.2) (replyBody x.2)

private def convertReply : Machine :=
  let ctx := decodedBody.pair (WordQuery.id replyInput).right
  let cut := (decodedTag.eqNat (WordQuery.const replyInput (natWord 0))).machine
  let thin := (decodedTag.eqNat (WordQuery.const replyInput (natWord 4))).machine
  let ready := ((WordQuery.const replyInput [true]).append decodedBody).machine
  cut.chooseQuery (ctx.machine.compose cutUpdate.machine) (thin.chooseQuery (ctx.machine.compose thinUpdate.machine) ready)

private lemma runs_convert_cut (a : OracleInput) (S : Shore a.G) :
    convertReply.runs (replyInput ⟨a,.base (.cut S)⟩)
      (false :: (Correction.units (Correction.unsaturated (realPoint a.guide) (a.G.cut a.G.links S))).word) := by
  let x : EncodedReply := ⟨a,.base (.cut S)⟩
  let ctx := decodedBody.pair (WordQuery.id replyInput).right
  have ht := (decodedTag.eqNat (WordQuery.const replyInput (natWord 0))).runs x
  change Machine.runs _ (replyInput x) [true] at ht
  exact Machine.runs_chooseQuery _ _ _ ht
    (fun _ => Machine.runs_compose _ _ _ _ _ (ctx.runs x) (cutUpdate.runs ⟨a,S⟩)) (by simp)

private lemma runs_convert_thin (a : OracleInput) (T : Edges a.G) (r : V a.G) (U : Finset (Edges a.G)) :
    convertReply.runs (replyInput ⟨a,.thin T r U⟩)
      (false :: (Correction.prices (Correction.unsaturated (realPoint a.guide) (a.G.links \ T))).word) := by
  let x : EncodedReply := ⟨a,.thin T r U⟩
  let ctx := decodedBody.pair (WordQuery.id replyInput).right
  have h0 := (decodedTag.eqNat (WordQuery.const replyInput (natWord 0))).runs x
  have h4 := (decodedTag.eqNat (WordQuery.const replyInput (natWord 4))).runs x
  change Machine.runs _ (replyInput x) [false] at h0
  change Machine.runs _ (replyInput x) [true] at h4
  exact Machine.runs_chooseQuery _ _ _ h0 (by simp) (fun _ => Machine.runs_chooseQuery _ _ _ h4
    (fun _ => Machine.runs_compose _ _ _ _ _ (ctx.runs x) (thinUpdate.runs ⟨a,T,r,U⟩)) (by simp))

private lemma runs_convert_buy (a : OracleInput) (H : Edges a.G) :
    convertReply.runs (replyInput ⟨a,.buy H⟩) (true :: setWord H) := by
  let x : EncodedReply := ⟨a,.buy H⟩
  have h0 := (decodedTag.eqNat (WordQuery.const replyInput (natWord 0))).runs x
  have h4 := (decodedTag.eqNat (WordQuery.const replyInput (natWord 4))).runs x
  change Machine.runs _ (replyInput x) [false] at h0
  change Machine.runs _ (replyInput x) [false] at h4
  exact Machine.runs_chooseQuery _ _ _ h0 (by simp) (fun _ => Machine.runs_chooseQuery _ _ _ h4 (by simp)
    (fun _ => ((WordQuery.const replyInput [true]).append decodedBody).runs x))

def searchDecision (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let oracle := clampedInput.machine.compose (roundingOracle K hK)
  let clamp := (oracle.pairOutput Machine.identityWord).compose convertReply
  lowerTest.machine.chooseQuery lowerUpdate.machine (budgetViolation.machine.chooseQuery budgetUpdate.machine clamp)

theorem runs_searchDecision (a : OracleInput) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ a.G.n) (hN : a.G.normal K)
    (hf : a.G.feasible univ) :
    (∃ H, a.G.purchase H ∧ (a.G.price H : ℝ) ≤ (2-4*sigma K)*(a.budget : ℝ) ∧
      (searchDecision K hK).runs a.word (true :: setWord H)) ∨
    (∃ d : Correction a.G, d.bounded K ∧ d.separates K a.budget (realPoint a.guide) ∧
      (searchDecision K hK).runs a.word (false :: d.word)) := by
  let x := realPoint a.guide
  have hClamp : realPoint (G := a.G) (fun e => min 1 (a.guide e)) = a.G.upperClamp x := a.clamped_point
  have hLow := lowerTest.runs a
  by_cases hlo : a.negativeCoords.Nonempty
  · have hr (e : E a.G) (he : e ∈ a.negativeCoords) : x e < 0 := by
      change (a.guide e : ℝ) < 0
      exact_mod_cast (mem_filter.mp he).2
    refine Or.inr ⟨Correction.units a.negativeCoords,Correction.units_bounded _ K hK,
      Correction.lower_mask_separates K a.budget x a.negativeCoords hlo hr,?_⟩
    rw [decide_eq_true hlo] at hLow
    exact Machine.runs_chooseQuery _ _ _ hLow (fun _ => lowerUpdate.runs a) (by simp)
  · have hEmpty := not_nonempty_iff_eq_empty.mp hlo
    rw [decide_eq_false hlo] at hLow
    have hBudget := budgetViolation.runs a
    by_cases hBudgetBad : a.budget < a.spend
    · have hz : (a.budget : ℝ) < a.G.z x := a.spend_eq ▸ (by exact_mod_cast hBudgetBad)
      refine Or.inr ⟨Correction.negative a.G.links,Correction.negative_bounded _ K hK hN Subset.rfl,
        Correction.budget_separates K a.budget x hz,?_⟩
      rw [decide_eq_true hBudgetBad] at hBudget
      exact Machine.runs_chooseQuery _ _ _ hLow (by simp) (fun _ =>
        Machine.runs_chooseQuery _ _ _ hBudget (fun _ => budgetUpdate.runs a) (by simp))
    · rw [decide_eq_false hBudgetBad] at hBudget
      have hz : a.G.z x ≤ (a.budget : ℝ) := a.spend_eq ▸ (by exact_mod_cast le_of_not_gt hBudgetBad)
      obtain ⟨reply,hRun,hCorrect⟩ := runs_roundingOracle a.clamped K hK hn hN hf
      have hOracle := Machine.runs_compose _ _ _ _ _ (clampedInput.runs a) hRun
      have hArgs := Machine.runs_pairOutput _ _ a.word _ _ hOracle (Machine.runs_identityWord a.word)
      have finish {w : Word} (hh : convertReply.runs (replyInput ⟨a,reply⟩) w) : (searchDecision K hK).runs a.word w :=
        Machine.runs_chooseQuery _ _ _ hLow (by simp) (fun _ =>
          Machine.runs_chooseQuery _ _ _ hBudget (by simp) (fun _ => Machine.runs_compose _ _ _ _ _ hArgs hh))
      cases reply with
      | budget =>
        have h : (a.budget : ℝ) < a.G.z (a.G.upperClamp x) := by
          simpa only [Reply.correct,clamped,hClamp] using hCorrect
        exact (not_lt_of_ge ((Correction.clampSpend_le x).trans hz) h).elim
      | buy H => exact Or.inl ⟨H,hCorrect.1,hCorrect.2,finish (runs_convert_buy a H)⟩
      | thin T r U =>
        have hr : ¬ a.G.thinRow K (a.G.upperClamp x) T U := by
          simpa only [clamped,hClamp] using hCorrect.2.2
        exact Or.inr ⟨Correction.prices (Correction.unsaturated x (a.G.links \ T)),
          Correction.prices_bounded _ K hK hN ((filter_subset _ _).trans sdiff_subset),
          Correction.thin_separates K a.budget x T r U hCorrect.1 hCorrect.2.1 hr,
          finish (runs_convert_thin a T r U)⟩
      | base row =>
        cases row with
        | lower e => exact (hCorrect.2 (a.clamped_box_rows hEmpty e hCorrect.1).1).elim
        | upper e => exact (hCorrect.2 (a.clamped_box_rows hEmpty e hCorrect.1).2).elim
        | cut S =>
          have hr : ¬ a.G.rowHolds (a.G.upperClamp x) (.cut S) := by
            simpa only [clamped,hClamp] using hCorrect.2
          exact Or.inr ⟨Correction.units (Correction.unsaturated x (a.G.cut a.G.links S)),
            Correction.units_bounded _ K hK,Correction.cut_separates K a.budget x S hCorrect.1 hr,
            finish (runs_convert_cut a S)⟩

end BoundedWeights.OracleInput
