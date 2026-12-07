module

public import Solution.Paths.BetweenEncoding
public import Solution.Paths.RetentionQueries
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.IndexedQueries
import Solution.Machines.UnaryLookups
import Solution.Machines.WordTransforms

/-! Check for retained endpoint positions spanning every original position. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

open Graph

@[expose] def spanInput (G : Graph) (P : Edges G) (A B : Shore G) : Word :=
  frameWord (graphWord G) (frameWord (setWord P) (frameWord (setWord A) (setWord B)))

private def allPositionArgs (G : Graph) (P : Edges G) (A : Shore G) (u v : V G) : Word :=
  frameWord (setWord A) (frameWord (List.replicate u.val true)
    (frameWord (List.replicate v.val true) (frameWord (graphWord G) (setWord P))))

private noncomputable def spanPosition : Machine :=
  let a := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let A := args.compose Machine.keepFrameContext
  let endpoints := args.compose Machine.takeFramePayload
  let member := (a.pairOutput A).compose Machine.bitAt
  let inside := (a.pairOutput endpoints).compose Machine.betweenVertices
  member.negateBit.orQuery inside

private lemma runs_spanPosition (G : Graph) (P : Edges G) (hP : G.forest P) (A : Shore G) (u v a : V G) :
    spanPosition.runs (frameWord (List.replicate a.val true) (allPositionArgs G P A u v))
      [decide (a ∈ A → G.between P u v a)] := by
  let d := frameWord (graphWord G) (setWord P)
  let endpoints := frameWord (List.replicate u.val true) (frameWord (List.replicate v.val true) d)
  let args := allPositionArgs G P A u v
  let i := List.replicate a.val true
  let w := frameWord i args
  have hi := Machine.runs_keepFrameContext i args
  have ha := Machine.runs_takeFramePayload i args
  have hm := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (setWord A) endpoints)
  have he := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (setWord A) endpoints)
  have hb := Machine.runs_bitAt (setWord A) a.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hMember := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hm) hb
  have hInside := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi he)
    (Machine.runs_betweenVertices G P hP u v a)
  have h := Machine.runs_orQuery _ _ (Machine.runs_negateBit _ hMember) hInside
  have he : (!decide (a ∈ A) || decide (G.between P u v a)) = decide (a ∈ A → G.between P u v a) := by
    rw [← decide_not,← Bool.decide_or]
    exact decide_eq_decide.mpr (by tauto)
  rw [he] at h
  exact h

private noncomputable def spansPair : Machine :=
  let v := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let u := rest.compose Machine.keepFrameContext
  let input := (rest.compose Machine.takeFramePayload)
  let graph := input.compose Machine.keepFrameContext
  let dataWord := input.compose Machine.takeFramePayload
  let P := dataWord.compose Machine.keepFrameContext
  let masks := dataWord.compose Machine.takeFramePayload
  let A := masks.compose Machine.keepFrameContext
  let B := masks.compose Machine.takeFramePayload
  let uIn := (u.pairOutput B).compose Machine.bitAt
  let vIn := (v.pairOutput B).compose Machine.bitAt
  let endpoints := u.pairOutput (v.pairOutput (graph.pairOutput P))
  let checks := ((graph.compose Machine.takeUnaryPrefix).pairOutput (A.pairOutput endpoints)).compose
    (Machine.indexedAll spanPosition)
  vIn.andQuery (uIn.andQuery checks)

private lemma runs_spansPair (G : Graph) (P : Edges G) (hP : G.forest P) (A B : Shore G) (u v : V G) :
    spansPair.runs (frameWord (List.replicate v.val true) (frameWord (List.replicate u.val true) (spanInput G P A B)))
      [decide (v ∈ B ∧ u ∈ B ∧ ∀ a ∈ A, G.between P u v a)] := by
  let uI := List.replicate u.val true
  let vI := List.replicate v.val true
  let masks := frameWord (setWord A) (setWord B)
  let dataWord := frameWord (setWord P) masks
  let input := spanInput G P A B
  let rest := frameWord uI input
  let w := frameWord vI rest
  have hv := Machine.runs_keepFrameContext vI rest
  have hRest := Machine.runs_takeFramePayload vI rest
  have hu := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_keepFrameContext uI input)
  have hi := Machine.runs_compose _ _ _ _ _ hRest (Machine.runs_takeFramePayload uI input)
  have hg := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_keepFrameContext (graphWord G) dataWord)
  have hd := Machine.runs_compose _ _ _ _ _ hi (Machine.runs_takeFramePayload (graphWord G) dataWord)
  have hp := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (setWord P) masks)
  have hm := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (setWord P) masks)
  have hA := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_keepFrameContext (setWord A) (setWord B))
  have hB := Machine.runs_compose _ _ _ _ _ hm (Machine.runs_takeFramePayload (setWord A) (setWord B))
  have hU := Machine.runs_bitAt (setWord B) u.val (by simp [setWord])
  have hV := Machine.runs_bitAt (setWord B) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hU hV
  have hUin := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hu hB) hU
  have hVin := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv hB) hV
  have hEnds := Machine.runs_pairOutput _ _ w _ _ hu (Machine.runs_pairOutput _ _ w _ _ hv
    (Machine.runs_pairOutput _ _ w _ _ hg hp))
  have hArgs := Machine.runs_pairOutput _ _ w _ _ hA hEnds
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hWidth := Machine.runs_compose _ _ _ _ _ hg hn
  have hAll := Machine.runs_indexedAll spanPosition G.n _ _ (runs_spanPosition G P hP A u v)
  have hc := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hWidth hArgs) hAll
  simpa only [spansPair,w,vI,rest,uI,input,Bool.decide_and] using Machine.runs_andQuery _ _ hVin
    (Machine.runs_andQuery _ _ hUin hc)

private noncomputable def spansFrom : Machine :=
  let count := ((Machine.takeFramePayload.compose Machine.keepFrameContext).compose Machine.takeUnaryPrefix)
  (count.pairOutput Machine.identityWord).compose (Machine.indexedExists spansPair)

private lemma runs_spansFrom (G : Graph) (P : Edges G) (hP : G.forest P) (A B : Shore G) (u : V G) :
    spansFrom.runs (frameWord (List.replicate u.val true) (spanInput G P A B))
      [decide (u ∈ B ∧ ∃ v ∈ B, ∀ a ∈ A, G.between P u v a)] := by
  let input := spanInput G P A B
  let i := List.replicate u.val true
  let w := frameWord i input
  have hg := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload i input)
    (Machine.runs_keepFrameContext (graphWord G) (frameWord (setWord P) (frameWord (setWord A) (setWord B))))
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hCount := Machine.runs_compose _ _ _ _ _ hg hn
  have hExists := Machine.runs_indexedExists spansPair G.n w _ (runs_spansPair G P hP A B u)
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hCount (Machine.runs_identityWord w)) hExists
  have he : decide (∃ v, v ∈ B ∧ u ∈ B ∧ ∀ a ∈ A, G.between P u v a) =
      decide (u ∈ B ∧ ∃ v ∈ B, ∀ a ∈ A, G.between P u v a) := by
    apply decide_eq_decide.mpr
    exact ⟨fun ⟨v,hv,hu,h⟩ => ⟨hu,v,hv,h⟩,fun ⟨hu,v,hv,h⟩ => ⟨v,hv,hu,h⟩⟩
  rw [he] at h
  exact h

noncomputable def Machine.spansPositions : Machine :=
  (((Machine.keepFrameContext.compose Machine.takeUnaryPrefix).pairOutput Machine.identityWord)).compose
    (Machine.indexedExists spansFrom)

theorem Machine.runs_spansPositions (G : Graph) (P : Edges G) (hP : G.forest P) (A B : Shore G) :
    Machine.spansPositions.runs (spanInput G P A B) [decide (G.spansPositions P A B)] := by
  let input := spanInput G P A B
  have hg := Machine.runs_keepFrameContext (graphWord G) (frameWord (setWord P) (frameWord (setWord A) (setWord B)))
  have hn : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hp := Machine.runs_pairOutput _ _ input _ _ (Machine.runs_compose _ _ _ _ _ hg hn) (Machine.runs_identityWord input)
  have h := Machine.runs_indexedExists spansFrom G.n input _ (runs_spansFrom G P hP A B)
  have he : decide (∃ u, u ∈ B ∧ ∃ v ∈ B, ∀ a ∈ A, G.between P u v a) =
      decide (G.spansPositions P A B) := decide_eq_decide.mpr Iff.rfl
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ hp h

end BoundedWeights
