module

public import Solution.Flow.NetworkEncoding
public import Solution.Machines.Reachability
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedMatrix
import Solution.Machines.IndexedQueries
import Solution.Machines.RationalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Read the directed positive-capacity adjacency matrix of a residual network. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Flow

@[expose] def Network.residualAdjacent (N : Network) (f : Label N → ℚ) (u v : Vertex N) : Bool :=
  decide (u = v ∨ ∃ a : Label N × Bool,
    residualTail N.tail N.head a = u ∧ residualHead N.tail N.head a = v ∧ 0 < residualCapacity N.capacity f a)

lemma Network.residualAdjacent_grow (N : Network) (f : Label N → ℚ) (U : Finset (Vertex N)) (u : Vertex N) :
    (∃ v, N.residualAdjacent f u v = true ∧ v ∈ U) ↔
      u ∈ extendResidualShore (residualTail N.tail N.head) (residualHead N.tail N.head) (residualCapacity N.capacity f) U := by
  simp only [Network.residualAdjacent,decide_eq_true_eq,extendResidualShore,mem_union,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨v,rfl | ⟨a,ha,hv,hpos⟩,hU⟩
    · exact Or.inl hU
    · exact Or.inr ⟨a,⟨hpos,hv.symm ▸ hU⟩,ha⟩
  · rintro (hu | ⟨a,⟨hpos,hhead⟩,ha⟩)
    · exact ⟨u,Or.inl rfl,hu⟩
    · exact ⟨_,Or.inr ⟨a,ha,rfl,hpos⟩,hhead⟩

@[expose] def Network.residualData (N : Network) (f : Label N → ℚ) : Word :=
  frameWord (List.replicate N.arcLabels.length true) (N.residualTable f)

private def residualQuery (N : Network) (f : Label N → ℚ) (u v : Vertex N) : Word :=
  frameWord (List.replicate v.val true) (frameWord (List.replicate u.val true) (frameWord (List.replicate N.n true) (N.residualData f)))

private noncomputable def activeResidualArc : Machine :=
  let a := Machine.keepFrameContext
  let vArgs := Machine.takeFramePayload
  let v := (vArgs.compose Machine.keepFrameContext).compose (Machine.reverseAppend [false])
  let uArgs := vArgs.compose Machine.takeFramePayload
  let u := (uArgs.compose Machine.keepFrameContext).compose (Machine.reverseAppend [false])
  let network := (uArgs.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let rows := network.compose Machine.takeFramePayload
  let row := (a.pairOutput rows).compose Machine.batchAt
  let low := (row.compose Machine.keepFrameContext).compose (Machine.reverseAppend [false])
  let rest := row.compose Machine.takeFramePayload
  let high := (rest.compose Machine.keepFrameContext).compose (Machine.reverseAppend [false])
  let capacity := rest.compose Machine.takeFramePayload
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  let positive := (zero.concatOutput capacity).compose Machine.lessRat
  (low.equalUnaryQuery u).andQuery ((high.equalUnaryQuery v).andQuery positive)

private lemma runs_activeResidualArc (N : Network) (f : Label N → ℚ) (u v : Vertex N)
    (i : Fin N.arcLabels.length) :
    let a := N.arcLabels.get i
    activeResidualArc.runs (frameWord (List.replicate i.val true) (residualQuery N f u v))
      [decide (residualTail N.tail N.head a = u ∧ residualHead N.tail N.head a = v ∧ 0 < residualCapacity N.capacity f a)] := by
  let a := N.arcLabels.get i
  let uIndex := List.replicate u.val true
  let vIndex := List.replicate v.val true
  let Nword := frameWord (List.replicate N.n true) (N.residualData f)
  let uArgs := frameWord uIndex Nword
  let vArgs := residualQuery N f u v
  let slot := List.replicate i.val true
  let w := frameWord slot vArgs
  have hSlot := Machine.runs_keepFrameContext slot vArgs
  have hVargs := Machine.runs_takeFramePayload slot vArgs
  have hV := Machine.runs_compose _ _ _ _ _ hVargs (Machine.runs_keepFrameContext vIndex uArgs)
  have hUargs := Machine.runs_compose _ _ _ _ _ hVargs (Machine.runs_takeFramePayload vIndex uArgs)
  have hU := Machine.runs_compose _ _ _ _ _ hUargs (Machine.runs_keepFrameContext uIndex Nword)
  have hn := Machine.runs_compose _ _ _ _ _ hUargs (Machine.runs_takeFramePayload uIndex Nword)
  have hNet := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_takeFramePayload (List.replicate N.n true) (N.residualData f))
  have hTable := Machine.runs_compose _ _ _ _ _ hNet
    (Machine.runs_takeFramePayload (List.replicate N.arcLabels.length true) (N.residualTable f))
  have hAt := Machine.runs_batchAt (N.arcLabels.map (N.residualRow f)) i.val (by simp)
  simp only [List.getElem_map,← List.get_eq_getElem] at hAt
  have hRow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hSlot hTable) hAt
  let lo := residualTail N.tail N.head a
  let hi := residualHead N.tail N.head a
  let loIndex := List.replicate lo.val true
  let hiIndex := List.replicate hi.val true
  let c := ratWord (residualCapacity N.capacity f a)
  let rest := frameWord hiIndex c
  have hLow := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_keepFrameContext loIndex rest)
  have hRest := Machine.runs_compose _ _ _ _ _ hRow (Machine.runs_takeFramePayload loIndex rest)
  have hHigh := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext hiIndex c)
  have hCap := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload hiIndex c)
  have hDelim (v : Vertex N) : (Machine.reverseAppend [false]).runs (List.replicate v.val true) (unaryIndexWord v.val) := by
    simpa only [unaryIndexWord,List.reverse_replicate] using Machine.runs_reverseAppend [false] (List.replicate v.val true)
  have hTail := Machine.runs_equalUnaryQuery _ _ (Machine.runs_compose _ _ _ _ _ hLow (hDelim lo))
    (Machine.runs_compose _ _ _ _ _ hU (hDelim u))
  have hHead := Machine.runs_equalUnaryQuery _ _ (Machine.runs_compose _ _ _ _ _ hHigh (hDelim hi))
    (Machine.runs_compose _ _ _ _ _ hV (hDelim v))
  have hz := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  have hNil : w.flatMap (fun _ => ([] : Word)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)
  rw [hNil,List.nil_append] at hz
  have hPos := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hz hCap)
    (Machine.runs_lessRat 0 (residualCapacity N.capacity f a))
  simpa only [activeResidualArc,Fin.val_inj,Bool.decide_and,lo,hi,a,Fin.eta,w] using
    Machine.runs_andQuery _ _ hTail (Machine.runs_andQuery _ _ hHead hPos)

private noncomputable def residualMatrixBit : Machine :=
  let uArgs := Machine.takeFramePayload
  let u := uArgs.compose Machine.contextUnaryField
  let v := Machine.contextUnaryField
  let net := (uArgs.compose Machine.takeFramePayload).compose Machine.takeFramePayload
  let count := net.compose Machine.keepFrameContext
  let any := (count.pairOutput Machine.identityWord).compose (Machine.indexedExists activeResidualArc)
  (u.equalUnaryQuery v).orQuery any

private lemma runs_residualMatrixBit (N : Network) (f : Label N → ℚ) (u v : Vertex N) :
    residualMatrixBit.runs (residualQuery N f u v) [N.residualAdjacent f u v] := by
  let nword := frameWord (List.replicate N.n true) (N.residualData f)
  let ui := List.replicate u.val true
  let vi := List.replicate v.val true
  let args := frameWord ui nword
  let w := residualQuery N f u v
  have hv := Machine.runs_contextUnaryField v.val args
  have hd := Machine.runs_takeFramePayload vi args
  have hu := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_contextUnaryField u.val nword)
  have hn := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload ui nword)
  have hNet := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_takeFramePayload (List.replicate N.n true) (N.residualData f))
  have hCount := Machine.runs_compose _ _ _ _ _ hNet
    (Machine.runs_keepFrameContext (List.replicate N.arcLabels.length true) (N.residualTable f))
  have h := Machine.runs_indexedExists activeResidualArc N.arcLabels.length w _ (runs_activeResidualArc N f u v)
  have hAny := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hCount (Machine.runs_identityWord w)) h
  have hOut := Machine.runs_orQuery _ _ (Machine.runs_equalUnaryQuery _ _ hu hv) hAny
  have he : (decide (u.val = v.val) || decide (∃ i : Fin N.arcLabels.length,
      let a := N.arcLabels.get i
      residualTail N.tail N.head a = u ∧ residualHead N.tail N.head a = v ∧ 0 < residualCapacity N.capacity f a)) =
      N.residualAdjacent f u v := by
    rw [← Bool.decide_or,Network.residualAdjacent]
    apply decide_eq_decide.mpr
    rw [Fin.val_inj]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨N.arcLabels.get i,hi⟩
    · rintro ⟨a,ha⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (N.mem_arcLabels a)
      exact ⟨i,hi.symm ▸ ha⟩
  rw [he] at hOut
  exact hOut

noncomputable def _root_.BoundedWeights.Machine.residualMatrix : Machine := Machine.indexedMatrix residualMatrixBit

theorem _root_.BoundedWeights.Machine.runs_residualMatrix (N : Network) (f : Label N → ℚ) :
    Machine.residualMatrix.runs (frameWord (List.replicate N.n true) (N.residualData f))
      (maskMatrixWord (adjacencyRows (N.residualAdjacent f))) :=
  Machine.runs_indexedMatrix residualMatrixBit N.n _ _ (runs_residualMatrixBit N f)

end BoundedWeights.Flow
