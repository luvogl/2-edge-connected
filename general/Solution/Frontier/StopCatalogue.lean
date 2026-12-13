module

public import Solution.Frontier.PhysicalStopQueries
public import Solution.Frontier.LeafRankQueries
import Solution.Machines.ComponentMasks
import Solution.Machines.Conditional
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.UnaryArithmetic
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! List the physical hierarchy stops and the artificial subdivision
stops, including their expansion masks, charges, and deficient cuts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

structure Candidate (a : FrontierInput) where
  shore : Shore a.Expanded
  physical : Shore a.G
  allowed : Bool
  exposed : Bool
  removable : Bool
  price : ℚ

namespace Candidate
variable {a : FrontierInput} (x : Candidate a)

@[expose] def cut : DeficiencyInput := a.detects x.shore

@[expose] def word : Word :=
  frameWord (setWord x.shore) (frameWord (setWord x.physical)
    (frameWord [x.allowed] (frameWord [x.exposed] (frameWord [x.removable]
      (frameWord (ratWord x.price) x.cut.replyWord)))))

end Candidate

variable (a : FrontierInput)

@[reducible, expose] def catalogueInput : Word :=
  frameWord a.expandedInput (setWord a.expandedRoot)

def catalogueArgs : WordQuery parsed catalogueInput :=
  prepareExpanded.pair (prepareExpanded.pipe expandedRootQuery)

@[reducible, expose] def subdivisionWord : Word := a.subdivision.word

def withSubdivision : WordQuery expandedInput subdivisionWord :=
  let raw := WordQuery.id expandedInput
  raw.left.left.pair (raw.right.pair raw.left.right.right.left)

@[expose] def physicalCandidate (F : Shore a.G) : Candidate a :=
  let x : ExtendJob := ⟨a,F⟩
  ⟨extendedShore a.G a.heavyLabels F,F,decide (F ⊂ a.C ∧ (F.card = 1 ∨ ∃ s ∈ a.table, a.G.canStop a.C a.X F s)),
    x.exposedBit,decide (1 < F.card),x.localPrice⟩

@[expose] def artificialCandidate (e : E a.G) : Candidate a :=
  if he : e ∈ a.heavyLabels then ⟨{middleVertex a.G a.heavyLabels e he},∅,true,false,true,0⟩ else
    ⟨∅,∅,false,false,false,0⟩

@[expose] def catalogue : List (Candidate a) :=
  (a.G.hierarchyRows a.d).map a.physicalCandidate ++ List.ofFn a.artificialCandidate

private abbrev PhysicalJob := (a : FrontierInput) × Shore a.G

@[reducible] private def physicalJob (x : PhysicalJob) : Word := frameWord (setWord x.2) x.1.catalogueInput

private def physicalRow : WordQuery physicalJob (fun x => (x.1.physicalCandidate x.2).word) :=
  let raw := WordQuery.id physicalJob
  let base : WordQuery physicalJob (fun x => (⟨x.1,x.2⟩ : ExtendJob).word) := raw.left.pair raw.right.left
  let expanded := base.pipe (expandShore.reindex (fun x : PhysicalJob => ⟨x.1,x.2⟩))
  let eligible := base.pipe (ExtendJob.admissible.reindex (fun x : PhysicalJob => ⟨x.1,x.2⟩))
  let exposed := base.pipe (ExtendJob.exposureQuery.reindex (fun x : PhysicalJob => ⟨x.1,x.2⟩))
  let price := base.pipe (ExtendJob.localPriceQuery.reindex (fun x : PhysicalJob => ⟨x.1,x.2⟩))
  let removable := (WordQuery.const physicalJob (natWord 1)).compareNat raw.left.maskTicks.natValue
  let sub := raw.right.left.pipe (withSubdivision.reindex (fun x : PhysicalJob => x.1))
  let defInput : WordQuery physicalJob (fun x => (x.1.detects (extendedShore x.1.G x.1.heavyLabels x.2)).word) :=
    sub.pair (raw.right.right.pair expanded)
  let split := defInput.pipe (DeficiencyInput.detectQuery.reindex
    (fun x : PhysicalJob => x.1.detects (extendedShore x.1.G x.1.heavyLabels x.2)))
  (expanded.pair (raw.left.pair (eligible.pair (exposed.pair (removable.pair (price.pair split)))))).castOutput
    (right := fun x => (x.1.physicalCandidate x.2).word) (fun x => by rw [physicalCandidate,Candidate.word]; rfl)

private abbrev ArtificialJob := (a : FrontierInput) × E a.G

@[reducible] private def artificialJob (x : ArtificialJob) : Word :=
  frameWord (List.replicate x.2.val true) x.1.catalogueInput

private abbrev ActiveJob := {x : ArtificialJob // x.2 ∈ x.1.heavyLabels}

private def artificialMember : WordQuery (fun x : ActiveJob => artificialJob x.val) (fun x =>
    setWord ({middleVertex x.val.1.G x.val.1.heavyLabels x.val.2 x.property} : Shore x.val.1.Expanded)) :=
  let raw := WordQuery.id (fun x : ActiveJob => artificialJob x.val)
  let a := fun x : ActiveJob => x.val.1
  let sub := raw.right.left.pipe (withSubdivision.reindex a)
  let mid := (raw.left.pair sub).pipe (SubdivisionInput.middleIndex.reindex
    (fun x : ActiveJob => ⟨x.val.1.subdivision,x.val.2,x.property⟩))
  let origCount := raw.right.left.left.left.vertexTicks (G := fun x : ActiveJob => x.val.1.G)
  let heavyCount := raw.right.left.right.maskTicks (S := fun x : ActiveJob => x.val.1.heavyLabels)
  let total : WordQuery (fun x : ActiveJob => artificialJob x.val)
      (fun x => List.replicate x.val.1.Expanded.n true) :=
    (origCount.append heavyCount).castOutput fun x => List.replicate_append_replicate
  (mid.pair (total.pair raw)).mapOutput Machine.singletonMask fun x =>
    Machine.runs_singletonMask (middleVertex x.val.1.G x.val.1.heavyLabels x.val.2 x.property) (artificialJob x.val)

private def artificialFields (flag : Bool) {T : Type} {word : T → Word} {a : T → FrontierInput}
    {F : (x : T) → Shore (a x).Expanded}
    (raw : WordQuery word (fun x => (a x).catalogueInput))
    (scope : WordQuery word (fun x => setWord (F x))) :
    WordQuery word (fun x => (⟨F x,∅,flag,false,flag,0⟩ : Candidate (a x)).word) :=
  let c : WordQuery word (fun x => setWord (a x).C) := raw.left.left.right.right.right.left
  let empty := c.diffMask c
  let sub := raw.left.pipe (withSubdivision.reindex a)
  let defInput : WordQuery word (fun x => ((a x).detects (F x)).word) := sub.pair (raw.right.pair scope)
  let split := defInput.pipe (DeficiencyInput.detectQuery.reindex (fun x => (a x).detects (F x)))
  (scope.pair (empty.pair ((WordQuery.const word [flag]).pair ((WordQuery.const word [false]).pair
    ((WordQuery.const word [flag]).pair ((WordQuery.const word (ratWord 0)).pair split)))))).castOutput
      (right := fun x => (⟨F x,∅,flag,false,flag,0⟩ : Candidate (a x)).word) (fun x => by simp [Candidate.word,Candidate.cut,sdiff_self])

private def artificialRow : WordQuery artificialJob (fun x => (x.1.artificialCandidate x.2).word) := by
  let raw := WordQuery.id artificialJob
  let flag := raw.left.maskBit (mask := fun x : ArtificialJob => x.1.heavyLabels) (i := fun x => x.2) raw.right.left.right
  let y := artificialFields true (a := fun x : ActiveJob => x.val.1) (raw.right.reindex (fun x : ActiveJob => x.val)) artificialMember
  let z := artificialFields false (a := fun x : ArtificialJob => x.1) raw.right (raw.right.right.diffMask raw.right.right)
  refine ⟨flag.machine.chooseQuery y.machine z.machine,fun x => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (flag.runs x)
  · intro hm
    have hm' : x.2 ∈ x.1.heavyLabels := of_decide_eq_true hm
    rw [artificialCandidate,dite_eq_left hm']
    exact y.runs ⟨x,hm'⟩
  · intro hm
    have hm' : x.2 ∉ x.1.heavyLabels := of_decide_eq_false hm
    rw [artificialCandidate,dite_eq_right hm']
    have h := z.runs x
    simpa only [sdiff_self,bot_eq_empty] using h

private abbrev HierarchyJob := (a : FrontierInput) × Fin (a.G.hierarchyRows a.d).length

@[reducible] def hierarchyInput (a : FrontierInput) : Word :=
  frameWord a.catalogueInput (wordBatch ((a.G.hierarchyRows a.d).map setWord))

@[reducible] private def hierarchyJob (x : HierarchyJob) : Word := frameWord (List.replicate x.2.val true) x.1.hierarchyInput

private def hierarchyRead : WordQuery hierarchyJob (fun x => (x.1.physicalCandidate ((x.1.G.hierarchyRows x.1.d).get x.2)).word) :=
  let raw := WordQuery.id hierarchyJob
  let rows : WordQuery hierarchyJob (fun x => wordBatch
      (List.ofFn fun i : Fin (x.1.G.hierarchyRows x.1.d).length => setWord ((x.1.G.hierarchyRows x.1.d).get i))) :=
    raw.right.right.castOutput fun x => by rw [← List.ofFn_getElem_eq_map]; rfl
  let set := raw.left.batchLookup (i := fun x : HierarchyJob => x.2) rows
  (set.pair raw.right.left).pipe (physicalRow.reindex (fun x : HierarchyJob => ⟨x.1,(x.1.G.hierarchyRows x.1.d).get x.2⟩))

private def hierarchyRowsQuery : WordQuery catalogueInput hierarchyInput :=
  let raw := WordQuery.id catalogueInput
  let a := fun x : FrontierInput => (⟨x.G,x.d,x.hD⟩ : HierarchyInput)
  let args : WordQuery catalogueInput (fun x => (a x).word) :=
    (raw.left.left.left.pair raw.left.left.right.left).castOutput fun x => by
      simp only [a,HierarchyInput.word,guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  raw.pair (args.pipe ((HierarchyInput.enumerate.reindex a).castOutput (fun x => by rfl)))

def hierarchyTicks : WordQuery catalogueInput (fun a => List.replicate (a.G.hierarchyRows a.d).length true) :=
  let raw := WordQuery.id catalogueInput
  let graph := raw.left.left.left
  let n := graph.vertexTicks (G := fun a : FrontierInput => a.G)
  let m := (graph.edgeTicks (G := fun a : FrontierInput => a.G)).nextTicks
  let times := (m.pair n).mapOutput Machine.repeatWord (fun a => Machine.runs_multiplyUnary (a.G.m+1) a.G.n)
  (n.append times).castOutput (fun a => by rw [List.replicate_append_replicate,a.G.hierarchyRows_length])

def catalogueQuery : WordQuery catalogueInput (fun a => wordBatch (a.catalogue.map Candidate.word)) :=
  let raw := WordQuery.id catalogueInput
  let a := (hierarchyTicks.pair hierarchyRowsQuery).indexedFramed (dataWord := hierarchyInput)
    (entry := fun a i => (a.physicalCandidate ((a.G.hierarchyRows a.d).get i)).word) hierarchyRead
  let b := ((raw.left.left.left.edgeTicks (G := fun a : FrontierInput => a.G)).pair raw).indexedFramed
    (dataWord := catalogueInput) (entry := fun a e => (a.artificialCandidate e).word) artificialRow
  (a.append b).castOutput (right := fun a => wordBatch (a.catalogue.map Candidate.word)) fun a => by
    simp only [catalogue,List.map_append,List.map_map,wordBatch,List.flatMap_append,List.map_ofFn,Function.comp_def]
    congr 1
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,List.get_eq_getElem,List.getElem_map]

end WeightedECSS.Frontier.FrontierInput
