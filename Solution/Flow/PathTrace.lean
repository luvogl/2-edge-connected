module

public import Solution.Flow.PathChoice
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Trace the descending search layers to recover the selected residual walk. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Flow

private def pathState (N : Network) (v : Vertex N) (P : List (Label N × Bool)) : Word :=
  frameWord (List.replicate v.val true) (N.pathWord P)

@[expose] def Network.pathPadding (N : Network) : Word := List.replicate (2*N.n+2*N.arcLabels.length+1) true

@[expose] def Network.pathJob (N : Network) (f : Label N → ℚ) (t : Vertex N) (k : ℕ) : Word :=
  frameWord (N.layerWord f t k) (frameWord (N.residualData f) N.pathPadding)

private noncomputable def pathTick : Machine :=
  let state := Machine.keepFrameContext
  let entry := Machine.takeFramePayload
  let v := state.compose Machine.keepFrameContext
  let layer := entry.compose Machine.keepFrameContext
  let here := (v.pairOutput layer).compose Machine.bitAt
  let dataWord := (entry.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let chosen := (v.pairOutput (layer.pairOutput dataWord)).compose Machine.chooseResidualArc
  let head := chosen.compose Machine.keepFrameContext
  let step := chosen.compose Machine.takeFramePayload
  let oldPath := state.compose Machine.takeFramePayload
  here.chooseQuery state (head.pairOutput (oldPath.concatOutput step))

private lemma runs_pathTick (N : Network) (f : Label N → ℚ) (t : Vertex N) (k : ℕ)
    (v : Vertex N) (P : List (Label N × Bool)) (v' : Vertex N) (P' : List (Label N × Bool))
    (hStay : v ∈ residualLayer N.tail N.head N.capacity f t k → v' = v ∧ P' = P)
    (hMove : v ∉ residualLayer N.tail N.head N.capacity f t k →
      ∃ a, N.arcLabels.find? (fun b => decide (residualTail N.tail N.head b = v ∧
        0 < residualCapacity N.capacity f b ∧ residualHead N.tail N.head b ∈ residualLayer N.tail N.head N.capacity f t k)) = some a ∧
        v' = residualHead N.tail N.head a ∧ P' = P ++ [a]) :
    pathTick.runs (frameWord (pathState N v P) (N.pathJob f t k)) (pathState N v' P') := by
  let U := residualLayer N.tail N.head N.capacity f t k
  let V := List.replicate v.val true
  let state := pathState N v P
  let entry := N.pathJob f t k
  let input := frameWord state entry
  let rest := frameWord (N.residualData f) N.pathPadding
  have hs := Machine.runs_keepFrameContext state entry
  have he := Machine.runs_takeFramePayload state entry
  have hv := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_keepFrameContext V (N.pathWord P))
  have hOld := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload V (N.pathWord P))
  have hu := Machine.runs_compose _ _ _ _ _ he (Machine.runs_keepFrameContext (setWord U) rest)
  have hr := Machine.runs_compose _ _ _ _ _ he (Machine.runs_takeFramePayload (setWord U) rest)
  have hNet := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext (N.residualData f) N.pathPadding)
  have hb := Machine.runs_bitAt (setWord U) v.val (by simp [setWord])
  simp only [setWord,List.getElem_ofFn,Fin.eta] at hb
  have hHere := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hv hu) hb
  apply Machine.runs_chooseQuery _ _ _ hHere
  · intro h
    obtain ⟨rfl,rfl⟩ := hStay (of_decide_eq_true h)
    exact hs
  · intro h
    obtain ⟨a,ha,rfl,rfl⟩ := hMove (of_decide_eq_false h)
    let head := List.replicate (residualHead N.tail N.head a).val true
    have hChoose := Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ input _ _ hv (Machine.runs_pairOutput _ _ input _ _ hu hNet))
      (Machine.runs_chooseResidualArc N f v U a ha)
    have hh := Machine.runs_compose _ _ _ _ _ hChoose (Machine.runs_keepFrameContext head (N.pathWord [a]))
    have hStep := Machine.runs_compose _ _ _ _ _ hChoose (Machine.runs_takeFramePayload head (N.pathWord [a]))
    have hPath := Machine.runs_concatOutput _ _ input _ _ hOld hStep
    have h := Machine.runs_pairOutput _ _ input _ _ hh hPath
    simpa only [pathState,Network.pathWord,List.map_append,wordBatch,List.flatMap_append,head] using h

private lemma pathTick_width (N : Network) (f : Label N → ℚ) (t : Vertex N) (k : ℕ)
    (v : Vertex N) (P : List (Label N × Bool)) (a : Label N × Bool) :
    (pathState N (residualHead N.tail N.head a) (P ++ [a])).length ≤
      (pathState N v P).length + (N.pathJob f t k).length := by
  have hi := N.arcIndex_lt a
  have hv := (residualHead N.tail N.head a).isLt
  simp only [pathState,Network.pathJob,Network.pathPadding,frameWord_length,List.length_replicate,Network.pathWord,
    List.map_append,wordBatch,List.flatMap_append,List.length_append,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,batch_entry_word_length,unaryIndexWord,List.length_singleton]
  omega

private lemma findPath_trace (N : Network) (f : Label N → ℚ) (t : Vertex N) (k : ℕ)
    (v : Vertex N) (P : List (Label N × Bool)) (hv : v ∈ residualLayer N.tail N.head N.capacity f t k) :
    ∃ Q, findResidualWalk N.tail N.head N.capacity f N.arcLabels t k v = some Q ∧
      InputBoundedWordFold pathTick (pathState N v P) (((List.range k).reverse).map (N.pathJob f t))
        (pathState N t (P ++ Q)) := by
  induction k generalizing v P with
  | zero =>
    have e : v = t := mem_singleton.mp hv
    subst v
    exact ⟨[], by simp [findResidualWalk], by simpa using WordFoldTrace.nil (pathState N t P)⟩
  | succ k ih =>
    let U := residualLayer N.tail N.head N.capacity f t k
    have hs : ((List.range (k+1)).reverse).map (N.pathJob f t) =
        N.pathJob f t k :: ((List.range k).reverse).map (N.pathJob f t) := by simp [List.range_succ]
    by_cases h : v ∈ U
    · obtain ⟨Q,hq,hTrace⟩ := ih v P h
      refine ⟨Q,?_,?_⟩
      · change (if v ∈ U then findResidualWalk N.tail N.head N.capacity f N.arcLabels t k v else _) = _
        rwa [ite_eq_left h]
      · rw [hs]
        exact .cons (runs_pathTick N f t k v P v P (fun _ => ⟨rfl,rfl⟩) (fun hn => (hn h).elim))
          (Nat.le_add_right _ _) hTrace
    · let acceptable (a : Label N × Bool) := decide (residualTail N.tail N.head a = v ∧
          0 < residualCapacity N.capacity f a ∧ residualHead N.tail N.head a ∈ U)
      have hva : v ∈ extendResidualShore (residualTail N.tail N.head) (residualHead N.tail N.head)
          (residualCapacity N.capacity f) U := by
        simpa only [residualLayer,Function.iterate_succ_apply',U] using hv
      obtain ⟨a₀,ha₀,htail⟩ := mem_image.mp ((mem_union.mp hva).resolve_left h)
      obtain ⟨hpos,hhead⟩ := (mem_filter.mp ha₀).2
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
        ⟨a₀,N.mem_arcLabels a₀,decide_eq_true ⟨htail,hpos,hhead⟩⟩ : (N.arcLabels.find? acceptable).isSome)
      have hOk : acceptable a = true := List.find?_some ha
      have hA : residualTail N.tail N.head a = v ∧ 0 < residualCapacity N.capacity f a ∧ residualHead N.tail N.head a ∈ U :=
        of_decide_eq_true hOk
      let w := residualHead N.tail N.head a
      obtain ⟨Q,hq,hTrace⟩ := ih w (P ++ [a]) hA.2.2
      refine ⟨a :: Q,?_,?_⟩
      · change (if v ∈ U then _ else (N.arcLabels.find? acceptable).bind _) = _
        rw [ite_eq_right h,ha]
        change (findResidualWalk N.tail N.head N.capacity f N.arcLabels t k w).map (List.cons a) = _
        rw [hq]
        rfl
      · rw [hs,show P ++ a :: Q = (P ++ [a]) ++ Q by simp]
        exact .cons (runs_pathTick N f t k v P w (P ++ [a]) (fun h' => (h h').elim) (fun _ => ⟨a,ha,rfl,rfl⟩))
          (pathTick_width N f t k v P a) hTrace

noncomputable def _root_.BoundedWeights.Machine.traceResidualPath : Machine :=
  (Machine.foldWords pathTick).compose Machine.takeFramePayload

theorem _root_.BoundedWeights.Machine.runs_traceResidualPath (N : Network) (f : Label N → ℚ)
    (s t : Vertex N) (hs : s ∈ residualLayer N.tail N.head N.capacity f t N.n)
    (P : List (Label N × Bool)) (hP : findResidualWalk N.tail N.head N.capacity f N.arcLabels t N.n s = some P) :
    Machine.traceResidualPath.runs
      (frameWord (frameWord (List.replicate s.val true) []) (wordBatch (((List.range N.n).reverse).map (N.pathJob f t))))
      (N.pathWord P) := by
  obtain ⟨Q,hq,htrace⟩ := findPath_trace N f t N.n s [] hs
  rw [hP,Option.some_inj] at hq
  subst Q
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_foldWords_inputBounded _ _ _ _ htrace)
    (Machine.runs_takeFramePayload (List.replicate t.val true) (N.pathWord P))

end BoundedWeights.Flow
