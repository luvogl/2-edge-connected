module

public import Solution.Packing.PackedGreedyMachine
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
import Solution.Packing.Algorithm
import Solution.Packing.Margin
import Solution.Rounding.Decision

/-! Test every packed pair and return the first usable greedy reply. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

private abbrev PackingItem := (a : OracleInput) × (Pair a.G × ℚ)

private def packingEntry (x : PackingItem) : Word :=
  frameWord (x.1.G.pairWord x.2.1 ++ ratWord x.2.2) x.1.word

private def unpackPair : WordQuery packingEntry (fun x => packedWord ⟨x.1,x.2.1⟩) :=
  let fields := WordQuery.id packingEntry
  let m := fields.right.pipe (edgeSize.reindex Sigma.fst)
  let twice := m.append m
  let width : WordQuery packingEntry (fun x => List.replicate (x.1.G.pairWord x.2.1).length true) :=
    (twice.append twice).castOutput fun _ => by
      simp only [Function.comp_apply,Graph.pairWord,Graph.arcsWord,setWord,List.length_append,List.length_ofFn,List.replicate_append_replicate]
  let pair := (width.pair fields.left).mapOutput Machine.takeCountedPrefix fun x =>
    Machine.runs_takeCountedPrefix (x.1.G.pairWord x.2.1) (ratWord x.2.2)
  pair.pair fields.right

private def answerItem (K : ℚ) : Machine := unpackPair.machine.compose (answerPacked K)

private def packRoot : WordQuery word (fun a => graphWord a.G ++ guideWord a.guide ++ natWord 0) :=
  (graph.append guideVector).append (WordQuery.const word (natWord 0))

def packingBranch (K : ℚ) : Machine :=
  let pack := packRoot.machine.compose (Machine.arborescencePackingWith true)
  (Machine.identityWord.pairOutput pack).compose ((Machine.mapSharedRecords (answerItem K)).compose Machine.keepFrameContext)

private structure PackedResult (a : OracleInput) where
  Q : Edges a.G
  U : Finset (Edges a.G)
  steps : ℕ
  out : Sum (Finset (Edges a.G)) (Edges a.G)

theorem runs_packingBranch (a : OracleInput) (K : ℚ) (hx : a.G.context K (realPoint a.guide))
    (hBudget : a.G.z (realPoint a.guide) ≤ (a.budget : ℝ))
    (hLarge : (gamma K : ℝ) ≤ a.G.slack (realPoint a.guide)/a.G.z (realPoint a.guide) ∨
      (gamma K : ℝ) ≤ a.G.delta (realPoint a.guide)) :
    ∃ reply : a.G.Reply, (packingBranch K).runs a.word (reply.word a.G) ∧
      reply.correct a.G K (realPoint a.guide) a.budget := by
  classical
  let G := a.G
  let x := realPoint a.guide
  have hn : 0 < G.n := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hx.2.1)
  let r : V G := ⟨0,hn⟩
  obtain ⟨w,hw,_,hPacking⟩ := Machine.runs_arborescencePackingWith true G K a.guide r hx
  let spec (D : Pair G) (R : PackedResult a) : Prop :=
    G.minimumTree D R.Q (rationalDiscount K a) ∧ G.initial D R.Q r R.U ∧
      Greedy G K x (G.free ∪ R.Q) R.U R.steps R.out ∧
      (answerPacked K).runs (packedWord ⟨a,D⟩)
        ((packedAnswer K a hn R.Q R.out).elim [] (fun reply => batchEntryWord (reply.word G)))
  have hExists (D : Pair G) (hD : D ∈ w.map Prod.fst) : ∃ R, spec D R := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hD
    obtain ⟨Q,U,n,out,hMin,hInit,hGreedy,hRun⟩ := runs_runPacked K a hx hn d.1 (hw.2.1 d hd)
    exact ⟨⟨Q,U,n,out⟩,hMin,hInit,hGreedy,runs_answerPacked K a hn d.1 Q out hRun⟩
  let result (D : Pair G) := if h : D ∈ w.map Prod.fst then (hExists D h).choose else
    (⟨∅,∅,0,.inr ∅⟩ : PackedResult a)
  have hResult (d : Pair G × ℚ) (hd : d ∈ w) : spec d.1 (result d.1) := by
    have hMem : d.1 ∈ w.map Prod.fst := List.mem_map.mpr ⟨d,hd,rfl⟩
    simpa only [result,dite_eq_left hMem] using (hExists d.1 hMem).choose_spec
  let answers (d : Pair G × ℚ) := packedAnswer K a hn (result d.1).Q (result d.1).out
  have hFeas (d : Pair G × ℚ) (hd : d ∈ w) :
      match (result d.1).out with
      | .inl U => G.reference (G.free ∪ (result d.1).Q) r U ∧ ¬ G.thinRow K x (G.free ∪ (result d.1).Q) U
      | .inr H => G.purchase ((result d.1).Q ∪ H) ∧
          (G.price H : ℝ) ≤ phi ((G.z x - G.spend x (result d.1).Q)/(1-eta K))
            (G.familyPrice (G.free ∪ (result d.1).Q) (result d.1).U) := by
    have h := hResult d hd
    have hh := ((relative_greedy G K x hx r d.1 (result d.1).Q (result d.1).U (hw.2.1 d hd) h.1.1 h.2.1).2
      _ _ h.2.2.1).2
    cases hOut : (result d.1).out <;> simpa only [hOut, G, x] using hh
  have hCorrect (d : Pair G × ℚ) (hd : d ∈ w) (reply : G.Reply) (hr : answers d = some reply) :
      reply.correct G K x a.budget := by
    have hh := hFeas d hd
    cases he : (result d.1).out with
    | inl U =>
      simp only [answers,he,packedAnswer,Option.some.injEq] at hr
      subst reply
      rw [he] at hh
      exact ⟨⟨(hResult d hd).1.1.2.2,subset_union_left⟩,hh⟩
    | inr H =>
      simp only [answers,he,packedAnswer] at hr
      by_cases hCost : purchaseAffordable K a ((result d.1).Q ∪ H)
      · simp only [hCost,ite_true,Option.some.injEq] at hr
        subst reply
        rw [he] at hh
        exact ⟨hh.1,(purchaseAffordable_iff K a _).mp hCost⟩
      · simp only [hCost,ite_false,reduceCtorEq] at hr
  have hFound : ∃ d ∈ w, (answers d).isSome := by
    by_contra! hNone
    let Q (D : Pair G) := (result D).Q
    let H (D : Pair G) := ((result D).out).elim (fun _ => ∅) id
    have hOut (d : Pair G × ℚ) (hd : d ∈ w) : (result d.1).out = .inr (H d.1) := by
      cases h : (result d.1).out with
      | inl U => exact (hNone d hd (by simp only [answers,h,packedAnswer,Option.isSome_some])).elim
      | inr A => simp only [H,h,Sum.elim_inr,id_eq]
    have hRuns : G.completedRuns K x r w Q H := by
      intro d hd
      have hr := hResult d hd
      refine ⟨(result d.1).U,(result d.1).steps,hr.2.1,?_⟩
      simpa only [hOut d hd] using hr.2.2.1
    obtain ⟨_,d,hd,hCost⟩ := completed_margin G K x hx r w hw Q hLarge (fun d hd => (hResult d hd).1) H hRuns
    have hβ : 0 ≤ (2:ℝ)-4*(sigma K:ℝ) := (by norm_num : (0:ℝ) ≤ 1301/1000).trans (rounding_factor_lower hx.1)
    have hc := (purchaseAffordable_iff K a (Q d.1 ∪ H d.1)).mpr (hCost.trans (mul_le_mul_of_nonneg_left hBudget hβ))
    exact hNone d hd (by simp only [answers,hOut d hd,packedAnswer,show (result d.1).Q = Q d.1 from rfl,hc,ite_true,Option.isSome_some])
  let encode (d : Pair G × ℚ) := G.pairWord d.1 ++ ratWord d.2
  obtain ⟨reply,⟨d,hd,ha⟩,hAnswer⟩ := exists_firstReply (answerItem K) a.word w encode answers
    (fun d hd => Machine.runs_compose _ _ _ _ _ (unpackPair.runs ⟨a,d⟩) (hResult d hd).2.2.2) hFound
  have hPack := Machine.runs_compose _ _ _ _ _ (packRoot.runs a) hPacking
  refine ⟨reply,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ (Machine.runs_identityWord a.word) hPack) hAnswer,
    hCorrect d hd reply ha⟩

end BoundedWeights.OracleInput
