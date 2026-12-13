module

public import Solution.Frontier.ColumnIntervals
public import Solution.Frontier.RouteAnswer
import Solution.Machines.CountedWords
import Solution.Machines.MaskSlices
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Project the expanded shores to the original graph and encode the
available stops, virtual crossings, and light bypass labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

private lemma original_mask {G : Graph} {J : Edges G} (S : Shore (subdivided G J)) :
    setWord S = setWord (originalPart G J S) ++
      List.ofFn (fun j : Fin J.card => decide (j.natAdd G.n ∈ S)) := by
  rw [setWord,ofFn_addCases]
  congr 1
  unfold setWord
  congr 1
  funext v
  apply decide_eq_decide.mpr
  exact (mem_originalPart _ _ _ _).symm

namespace WordQuery

def originalMask {T : Type} {word : T → Word} {G : T → Graph} {J : (x : T) → Edges (G x)}
    {S : (x : T) → Shore (subdivided (G x) (J x))}
    (n : WeightedECSS.WordQuery word (fun x => List.replicate (G x).n true))
    (scope : WeightedECSS.WordQuery word (fun x => setWord (S x))) :
    WeightedECSS.WordQuery word (fun x => setWord (originalPart (G x) (J x) (S x))) :=
  (n.pair scope).mapOutput Machine.takeCountedPrefix fun x => by
    have h := Machine.runs_takeCountedPrefix (setWord (originalPart (G x) (J x) (S x)))
      (List.ofFn (fun j : Fin (J x).card => decide (j.natAdd (G x).n ∈ S x)))
    rw [← original_mask (S x)] at h
    simpa only [setWord,List.length_ofFn] using h

end WordQuery

namespace FrontierInput.GuessJob

variable (x : GuessJob)

lemma record_price (i : x.Column) : (x.columnRecord i).price = x.frontierRoutes.score i := by
  have hp := x.physical_eq i
  change (x.columnRecord i).physical = x.frontierRoutes.physical i at hp
  rcases x.a.candidate_cases (x.record_mem i) (x.record_good i) with ⟨F,hF,h⟩ | ⟨e,he,h⟩
  · have hEq : x.frontierRoutes.physical i = F := by rw [← hp,h]; rfl
    rw [h,FrontierRoutes.score,hEq,ite_eq_left (x.a.G.cluster_nonempty hF)]
    rfl
  · have hEq : x.frontierRoutes.physical i = ∅ := by rw [← hp,h,artificialCandidate,dite_eq_left he]
    rw [h,artificialCandidate,dite_eq_left he,FrontierRoutes.score,hEq,ite_eq_right (Finset.not_nonempty_empty)]

@[expose] def originalLeft (i : x.Column) : Shore x.a.G :=
  originalPart x.a.G x.a.heavyLabels (x.leftSide i)

@[expose] def originalRight (i : x.Column) : Shore x.a.G :=
  originalPart x.a.G x.a.heavyLabels (x.rightSide i)

lemma sides_disjoint (i : x.Column) : Disjoint (x.originalLeft i) (x.originalRight i) := by
  apply disjoint_left.mpr
  intro v hv hw
  have hl : originalVertex x.a.G x.a.heavyLabels v ∈ x.leftSide i := (mem_originalPart _ _ _ _).mp hv
  have hr : originalVertex x.a.G x.a.heavyLabels v ∈ x.rightSide i := (mem_originalPart _ _ _ _).mp hw
  unfold leftSide at hl
  unfold rightSide at hr
  cases h : (x.columnRecord i).cut.reply with
  | none => rw [h] at hl; exact notMem_empty _ hl
  | some b =>
    rw [h] at hl hr
    exact disjoint_left.mp b.disjoint hl hr

private lemma links_cut_cut {G : Graph} {L R : Shore G} (h : Disjoint L R) :
    G.cut (G.cut univ L) R = linksBetween G L R := by
  ext e
  have ha (hn : (G.ends e).1 ∈ L) (hp : (G.ends e).1 ∈ R) := disjoint_left.mp h hn hp
  have hb (hn : (G.ends e).2 ∈ L) (hp : (G.ends e).2 ∈ R) := disjoint_left.mp h hn hp
  simp only [Graph.mem_cut_iff,mem_univ,true_and,mem_linksBetween]
  tauto

private def virtualUsed (i : x.Column) : Bool :=
  decide (x.a.G.cut x.a.X (x.columnRecord i).physical = ∅) &&
    decide ((x.a.G.cut x.a.X (x.originalLeft i)).card = 1)

private lemma demand_bit (i : x.Column) :
    (x.test i && !(x.virtualUsed i)) = x.frontierRoutes.need i := by
  have hEq := x.physical_eq i
  change (x.columnRecord i).physical = x.frontierRoutes.physical i at hEq
  by_cases ht : x.test i = true
  · have h := (x.test_iff i).mp ht
    have hSome : (x.a.detects (x.column i)).reply.isSome := (mem_filter.mp h).2.2
    let b := (x.a.detects (x.column i)).reply.get hSome
    have hB : (x.a.detects (x.column i)).reply = some b := (Option.some_get _).symm
    have hL : x.leftSide i = b.left := (x.tested_shores i h).1
    unfold FrontierRoutes.need
    have hi : x.frontierRoutes.inspected i = some b := by
      unfold FrontierRoutes.inspected
      exact (ite_eq_left h).trans hB
    rw [hi]
    change (x.test i && !(x.virtualUsed i)) = decide (¬ x.frontierRoutes.usesVirtual i b)
    simp only [ht,Bool.true_and,virtualUsed,originalLeft,hL,hEq,FrontierRoutes.usesVirtual,Graph.virtualCross]
    by_cases hP : x.a.G.cut x.a.X (x.frontierRoutes.physical i) = ∅ <;>
      by_cases hC : (x.a.G.cut x.a.X (originalPart x.a.G x.a.heavyLabels b.left)).card = 1 <;> simp [hP,hC]
  · have hn := Bool.eq_false_of_not_eq_true ht
    have hn' := fun hm => ht ((x.test_iff i).mpr hm)
    have hi : x.frontierRoutes.inspected i = none := ite_eq_right hn'
    simp only [hn,Bool.false_and,FrontierRoutes.need,hi]
    rfl

private def lightBetween (i : x.Column) : Edges x.a.G :=
  linksBetween x.a.G (x.originalLeft i) (x.originalRight i) \ x.a.heavyLabels

private lemma ready_bit (i : x.Column) (e : E x.a.G) :
    (x.test i && decide (e ∈ x.lightBetween i)) = x.frontierRoutes.ready i e := by
  by_cases ht : x.test i = true
  · have h := (x.test_iff i).mp ht
    have hSome : (x.a.detects (x.column i)).reply.isSome := (mem_filter.mp h).2.2
    let b := (x.a.detects (x.column i)).reply.get hSome
    have hB : (x.a.detects (x.column i)).reply = some b := (Option.some_get _).symm
    have hS := x.tested_shores i h
    have hi : x.frontierRoutes.inspected i = some b := by
      unfold FrontierRoutes.inspected
      exact (ite_eq_left h).trans hB
    simp only [ht,Bool.true_and,FrontierRoutes.ready,hi,lightBetween,originalLeft,originalRight,hS.1,hS.2]
    rfl
  · have hn := Bool.eq_false_of_not_eq_true ht
    have hn' := fun hm => ht ((x.test_iff i).mpr hm)
    have hi : x.frontierRoutes.inspected i = none := ite_eq_right hn'
    simp only [hn,Bool.false_and,FrontierRoutes.ready,hi]
    rfl

def rankContext : WordQuery rankData context :=
  (WordQuery.id rankData).right.right.right.left

def contextParsed : WordQuery context (fun x => x.a.parsed) :=
  (WordQuery.id context).left.right.left.left.left

def contextHeavy : WordQuery context (fun x => setWord x.a.heavyLabels) :=
  (WordQuery.id context).left.right.left.left.right

private def readContext : WordQuery rankRead (fun r => r.1.context) :=
  (WordQuery.id rankRead).right.pipe (rankContext.reindex (fun r : ReadColumn => r.1))

private def readParsed : WordQuery rankRead (fun r => r.1.a.parsed) :=
  readContext.pipe (contextParsed.reindex (fun r : ReadColumn => r.1))

private def readGraph : WordQuery rankRead (fun r => graphWord r.1.a.G) := readParsed.left

private def readLeft : WordQuery rankRead (fun r => setWord (r.1.originalLeft r.2)) :=
  WordQuery.originalMask (J := fun r : ReadColumn => r.1.a.heavyLabels)
    (readGraph.vertexTicks (G := fun r : ReadColumn => r.1.a.G)) rankRecord.right.right.right.right.right.left

private def readRight : WordQuery rankRead (fun r => setWord (r.1.originalRight r.2)) :=
  WordQuery.originalMask (J := fun r : ReadColumn => r.1.a.heavyLabels)
    (readGraph.vertexTicks (G := fun r : ReadColumn => r.1.a.G)) rankRecord.right.right.right.right.right.right.left

private def demandQuery : WordQuery rankRead (fun r => [r.1.frontierRoutes.need r.2]) :=
  let X : WordQuery rankRead (fun r => setWord r.1.a.X) := readParsed.right.right.right.right.left
  let cutPart := readGraph.cutMask X rankRecord.right.right.right.right.left
  let cutLeft := readGraph.cutMask X readLeft
  let zero := cutPart.maskTicks.natValue.eqNat (WordQuery.const rankRead (natWord 0))
  let one := cutLeft.maskTicks.natValue.eqNat (WordQuery.const rankRead (natWord 1))
  (rankRecord.right.right.left.andBit (zero.andBit one).notBit).castOutput fun r => by
    have he : decide ((r.1.a.G.cut r.1.a.X (r.1.columnRecord r.2).physical).card = 0) =
        decide (r.1.a.G.cut r.1.a.X (r.1.columnRecord r.2).physical = ∅) :=
      decide_eq_decide.mpr Finset.card_eq_zero
    rw [he]
    exact congrArg (fun b => [b]) (r.1.demand_bit r.2)

private def lightQuery : WordQuery rankRead (fun r => setWord (r.1.lightBetween r.2)) :=
  let X : WordQuery rankRead (fun r => setWord r.1.a.X) := readParsed.right.right.right.right.left
  let full := (X.diffMask X).complementMask
  let crossing := readGraph.cutMask (readGraph.cutMask full readLeft) readRight
  let heavy := readContext.pipe (contextHeavy.reindex (fun r : ReadColumn => r.1))
  (crossing.diffMask heavy).castOutput fun r => by
    rw [sdiff_self,sdiff_bot,links_cut_cut (r.1.sides_disjoint r.2),lightBetween]

private def lightWithFlag : WordQuery rankRead (fun r => List.ofFn (r.1.frontierRoutes.readyMem r.2)) :=
  let zero := lightQuery.diffMask lightQuery
  let cut := rankRecord.right.right.left
  ((cut.choose lightQuery zero).append (WordQuery.const rankRead [false])).castOutput fun r => by
    rw [ofFn_lastCases]
    congr 1
    · by_cases ht : r.1.test r.2 = true
      · rw [ite_eq_left ht]
        unfold setWord
        congr 1
        funext e
        simpa only [ht,Bool.true_and,FrontierRoutes.readyMem,Fin.lastCases_castSucc] using r.1.ready_bit r.2 e
      · have hh := Bool.eq_false_of_not_eq_true ht
        rw [ite_eq_right ht,sdiff_self,bot_eq_empty]
        unfold setWord
        congr 1
        funext e
        simpa only [hh,Bool.false_and,FrontierRoutes.readyMem,Fin.lastCases_castSucc,notMem_empty,decide_false] using r.1.ready_bit r.2 e
    · rw [FrontierRoutes.readyMem,Fin.lastCases_last]

def segmentRecord : WordQuery rankRead (fun r => r.1.frontierRoutes.routes.stopRow r.2) :=
  let endpoints := rankEndpoints
  let enabled := rankRecord.right.left.castOutput (right := fun r => [r.1.frontierRoutes.routes.available r.2])
    (fun r => congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr ((r.1.enabled_iff r.2).trans (Iff.of_eq decide_eq_true_eq).symm)))
  let price : WordQuery rankRead (fun r => ratWord (r.1.frontierRoutes.routes.base r.2)) :=
    rankRecord.right.right.right.right.right.right.right.castOutput fun r => congrArg ratWord (r.1.record_price r.2)
  endpoints.left.pair (endpoints.right.pair (enabled.pair (demandQuery.pair (lightWithFlag.pair price))))

def routeInputQuery : WordQuery rankData (fun x => x.frontierRoutes.routes.input) :=
  let raw := WordQuery.id rankData
  let root := raw.right.pipe pivotRoot
  let prep := rankContext.pipe contextParsed
  let n := root.maskTicks
  let stops := raw.right.right.left
  let m := prep.left.edgeTicks (G := fun x : GuessJob => x.a.G)
  let d : WordQuery rankData (fun x => vectorWord x.frontierRoutes.memoryPrice) :=
    (prep.right.left.append (WordQuery.const rankData (ratWord 0))).castOutput fun x => by
      unfold vectorWord
      rw [ofFn_lastCases,List.flatMap_append]
      simp only [FrontierRoutes.memoryPrice,Fin.lastCases_castSucc,Fin.lastCases_last,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
  let rows := (stops.pair raw).indexedFramed (dataWord := rankData)
    (entry := fun x i => x.frontierRoutes.routes.stopRow i) segmentRecord
  n.pair (stops.pair (m.pair (d.pair rows)))

end FrontierInput.GuessJob
end WeightedECSS.Frontier
