module

public import Solution.Frontier.ExpandedHierarchy
import Solution.Ascending.EligibilityEncoding
import Solution.Graph.ShoreMaskEncoding
import Solution.Machines.GraphHeader
import Solution.Machines.SelectionQueries
import Solution.Machines.Batch
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Compute subdivision flags once and extend each physical shore with
the heavy labels whose two endpoints it contains. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

private abbrev EdgeJob := (a : FrontierInput) × E a.G

@[reducible] private def edgeJob (x : EdgeJob) : Word :=
  frameWord (List.replicate x.2.val true) x.1.parsed

private def highFlag : WordQuery edgeJob (fun x => [decide ((98 : ℚ)/100 ≤ x.1.g x.2)]) :=
  let raw := WordQuery.id edgeJob
  let value := raw.left.ratAt (n := fun x : EdgeJob => x.1.G.m) (i := fun x => x.2)
    (values := fun x => x.1.g) raw.right.right.right.left
  (value.lessRat (WordQuery.const edgeJob (ratWord (98/100)))).notBit.castOutput (fun x => by
    simp only [← decide_not,not_lt])

def heavyQuery : WordQuery parsed (fun a => setWord a.heavyLabels) :=
  let raw := WordQuery.id parsed
  let m := raw.left.edgeTicks (G := fun a : FrontierInput => a.G)
  let internal := raw.left.internalMask (G := fun a : FrontierInput => a.G) (B := fun _ => univ)
    m.univMask raw.right.right.right.left
  let heavy := (m.pair raw).writeMask (dataWord := parsed) (p := fun a e => (98 : ℚ)/100 ≤ a.g e) highFlag
  (internal.interMask heavy).castOutput fun a => by
    congr 1
    ext e
    simp only [heavyLabels,mem_inter,mem_filter,mem_univ,true_and]

@[reducible, expose] def expandedInput (a : FrontierInput) : Word := frameWord a.parsed (setWord a.heavyLabels)

def prepareExpanded : WordQuery parsed expandedInput := (WordQuery.id parsed).pair heavyQuery

def subdividedGraph : WordQuery expandedInput (fun a => graphWord a.subdivision.graph) :=
  let raw := WordQuery.id expandedInput
  (raw.left.left.pair (raw.right.pair raw.left.right.right.left)).pipe
    (SubdivisionInput.encode.reindex FrontierInput.subdivision)

structure ExtendJob where
  a : FrontierInput
  F : Shore a.G

@[reducible, expose] def ExtendJob.word (x : ExtendJob) : Word := frameWord (setWord x.F) x.a.expandedInput
@[expose] def ExtendJob.internal (x : ExtendJob) : Edges x.a.G := x.a.G.internal univ x.F

private abbrev ExtendedLabel := (x : ExtendJob) × E x.a.G

@[reducible] private def extendedLabel (x : ExtendedLabel) : Word :=
  frameWord (List.replicate x.2.val true) (frameWord (setWord x.1.a.heavyLabels) (setWord x.1.internal))

private def extendBit : WordQuery extendedLabel (fun x =>
    if x.2 ∈ x.1.a.heavyLabels then [decide (x.2 ∈ x.1.internal)] else []) :=
  let raw := WordQuery.id extendedLabel
  let active := raw.left.maskBit (mask := fun x : ExtendedLabel => x.1.a.heavyLabels) (i := fun x => x.2) raw.right.left
  let inside := raw.left.maskBit (mask := fun x : ExtendedLabel => x.1.internal) (i := fun x => x.2) raw.right.right
  (active.choose inside (WordQuery.const extendedLabel [])).castOutput fun x => by
    by_cases h : x.2 ∈ x.1.a.heavyLabels <;> simp [h]

private lemma ExtendJob.expandedWord (x : ExtendJob) :
    setWord (extendedShore x.a.G x.a.heavyLabels x.F) =
      setWord x.F ++ (x.a.heavyLabels.sort (· ≤ ·)).map fun e => decide (e ∈ x.internal) := by
  rw [setWord]
  have h : (fun i : V x.a.Expanded => decide (i ∈ extendedShore x.a.G x.a.heavyLabels x.F)) =
      Fin.append (fun v : V x.a.G => decide (v ∈ x.F))
        (fun i : Fin x.a.heavyLabels.card => decide (x.a.heavyLabels.orderEmbOfFin rfl i ∈ x.internal)) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro v
      rw [Fin.append_left]
      exact decide_eq_decide.mpr (original_mem_extended x.a.G x.a.heavyLabels x.F v)
    · intro j
      rw [Fin.append_right]
      let e := x.a.heavyLabels.orderIsoOfFin rfl j
      have hMid : middleVertex x.a.G x.a.heavyLabels e.val e.property = j.natAdd x.a.G.n := by
        change ((x.a.heavyLabels.orderIsoOfFin rfl).symm e).natAdd _ = _
        rw [OrderIso.symm_apply_apply]
      rw [← hMid]
      exact decide_eq_decide.mpr (middle_mem_extended x.a.G x.a.heavyLabels x.F e.val e.property)
  rw [h,List.ofFn_fin_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_ofFn,List.getElem_map,Finset.orderEmbOfFin_apply,Fin.val_cast]
    rfl

def expandShore : WordQuery ExtendJob.word (fun x => setWord (extendedShore x.a.G x.a.heavyLabels x.F)) :=
  let raw := WordQuery.id ExtendJob.word
  let g := raw.right.left.left
  let m := g.edgeTicks (G := fun x : ExtendJob => x.a.G)
  let inside := g.internalMask (G := fun x : ExtendJob => x.a.G) (B := fun _ => univ) m.univMask raw.left
  let basis := m.pair (raw.right.right.pair inside)
  let extra := basis.indexed (dataWord := fun x => frameWord (setWord x.a.heavyLabels) (setWord x.internal))
    (entry := fun x e => if e ∈ x.a.heavyLabels then [decide (e ∈ x.internal)] else []) extendBit
  (raw.left.append extra).castOutput fun x => by rw [x.expandedWord,flatten_selected_finRange]

def expandedRootQuery : WordQuery expandedInput (fun a => setWord a.expandedRoot) :=
  let raw := WordQuery.id expandedInput
  (raw.left.right.right.right.left.pair raw).pipe
    (expandShore.reindex (fun a => ⟨a,a.C⟩))

end WeightedECSS.Frontier.FrontierInput
