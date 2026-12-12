module

public import Solution.Packing.PairChoice
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.WordFolds

/-! Extend each partial tree in turn, preserving the encoded state width. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def swapPairState : Machine :=
  let D := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let R := rest.compose Machine.keepFrameContext
  let next := rest.compose Machine.takeFramePayload
  let S := next.compose Machine.keepFrameContext
  let trees := (next.compose Machine.takeFramePayload).compose Machine.swapFrame
  D.pairOutput (S.pairOutput (R.pairOutput trees))

private lemma runs_swapPairState {G : Graph} (q : PairState G) : swapPairState.runs q.word q.swap.word := by
  let D := G.arcsWord q.remaining
  let R := setWord q.firstShore
  let S := setWord q.secondShore
  let P := G.arcsWord q.firstTree
  let Q := G.arcsWord q.secondTree
  let trees := frameWord P Q
  let after := frameWord S trees
  let rest := frameWord R after
  have hD := Machine.runs_keepFrameContext D rest
  have hr := Machine.runs_takeFramePayload D rest
  have hR := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext R after)
  have hn := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload R after)
  have hS := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_keepFrameContext S trees)
  have hT := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_takeFramePayload S trees)
  have hSwap := Machine.runs_compose _ _ _ _ _ hT (Machine.runs_swapFrame P Q)
  exact Machine.runs_pairOutput _ _ q.word _ _ hD (Machine.runs_pairOutput _ _ q.word _ _ hS
    (Machine.runs_pairOutput _ _ q.word _ _ hR hSwap))

private lemma runs_fullMask {n : ℕ} (A : Finset (Fin n)) : Machine.allBits.runs (setWord A) [decide (A = univ)] := by
  have h := Machine.runs_allBits (setWord A)
  have he : (setWord A).all id = decide (A = univ) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,id_eq,setWord,List.mem_ofFn,decide_eq_true_eq]
    constructor
    · intro q
      exact eq_univ_of_forall fun i => of_decide_eq_true (q _ ⟨i,rfl⟩)
    · rintro rfl b ⟨i,rfl⟩
      exact decide_eq_true (mem_univ _)
  rwa [he] at h

private noncomputable def pairGrowTick : Machine :=
  let header := Machine.keepFrameContext
  let q := Machine.takeFramePayload
  let rest := q.compose Machine.takeFramePayload
  let R := rest.compose Machine.keepFrameContext
  let S := (rest.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let fullR := R.compose Machine.allBits
  let fullS := S.compose Machine.allBits
  let other := (header.pairOutput (q.compose swapPairState)).compose (Machine.growFirstTree.compose swapPairState)
  fullR.chooseQuery (fullS.chooseQuery q other) Machine.growFirstTree

private lemma runs_pairGrowTick {G : Graph} (q : PairState G) (r : V G) (D : Arcs G) (hq : q.valid r D) :
    ∃ q' : PairState G, pairGrowTick.runs (frameWord G.directedHeader q.word) q'.word ∧ q'.valid r D ∧
      q'.deficit = q.deficit - 1 := by
  let DWord := G.arcsWord q.remaining
  let R := setWord q.firstShore
  let S := setWord q.secondShore
  let trees := frameWord (G.arcsWord q.firstTree) (G.arcsWord q.secondTree)
  let rest := frameWord R (frameWord S trees)
  let H := G.directedHeader
  let w := frameWord H q.word
  have hH := Machine.runs_keepFrameContext H q.word
  have hqWord := Machine.runs_takeFramePayload H q.word
  have hr := Machine.runs_compose _ _ _ _ _ hqWord (Machine.runs_takeFramePayload DWord rest)
  have hR := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext R (frameWord S trees))
  have hn := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload R (frameWord S trees))
  have hS := Machine.runs_compose _ _ _ _ _ hn (Machine.runs_keepFrameContext S trees)
  have hFullR := Machine.runs_compose _ _ _ _ _ hR (runs_fullMask q.firstShore)
  have hFullS := Machine.runs_compose _ _ _ _ _ hS (runs_fullMask q.secondShore)
  by_cases hRall : q.firstShore = univ
  · by_cases hSall : q.secondShore = univ
    · refine ⟨q,?_,hq,?_⟩
      · exact Machine.runs_chooseQuery _ _ _ hFullR
          (fun _ => Machine.runs_chooseQuery _ _ _ hFullS (fun _ => hqWord)
            (fun h => (of_decide_eq_false h hSall).elim)) (fun h => (of_decide_eq_false h hRall).elim)
      · rw [q.deficit_eq_zero_iff.mpr ⟨hRall,hSall⟩]
    · have hs := q.swap_valid r D hq
      obtain ⟨a,ha,hStep⟩ := Machine.runs_growFirstTree q.swap (q.swap.exists_growFirst r D hs hSall)
      let q' := q.swap.growFirst a
      have hGrow := q.swap.growFirst_valid r D hs a ha
      have hdef := q.swap.deficit_growFirst a ha
      have hSwap := Machine.runs_compose _ _ _ _ _ hqWord (runs_swapPairState q)
      have hPrep := Machine.runs_pairOutput _ _ w _ _ hH hSwap
      have hOther := Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_compose _ _ _ _ _ hStep (runs_swapPairState q'))
      refine ⟨q'.swap,?_,q'.swap_valid r D hGrow,?_⟩
      · exact Machine.runs_chooseQuery _ _ _ hFullR
          (fun _ => Machine.runs_chooseQuery _ _ _ hFullS (fun h => (hSall (of_decide_eq_true h)).elim)
            (fun _ => hOther)) (fun h => (of_decide_eq_false h hRall).elim)
      · rw [PairState.deficit_swap,← q.deficit_swap]
        exact (Nat.eq_sub_of_add_eq hdef)
  · obtain ⟨a,ha,hStep⟩ := Machine.runs_growFirstTree q (q.exists_growFirst r D hq hRall)
    exact ⟨q.growFirst a,
      Machine.runs_chooseQuery _ _ _ hFullR (fun h => (hRall (of_decide_eq_true h)).elim) (fun _ => hStep),
      q.growFirst_valid r D hq a ha,Nat.eq_sub_of_add_eq (q.deficit_growFirst a ha)⟩

private lemma pairState_width {G : Graph} (q q' : PairState G) : q.word.length = q'.word.length := by
  simp only [PairState.word,frameWord_length,Graph.arcsWord,List.length_append,setWord,List.length_ofFn]

noncomputable def Machine.foldPair : Machine :=
  Machine.foldWords (Machine.swapFrame.compose pairGrowTick)

theorem Machine.runs_foldPair {G : Graph} (q : PairState G) (r : V G) (D : Arcs G) (hq : q.valid r D)
    (k : ℕ) (hk : q.deficit ≤ k) :
    ∃ q' : PairState G, Machine.foldPair.runs (frameWord q.word (wordBatch (List.replicate k G.directedHeader))) q'.word ∧
      q'.valid r D ∧ q'.deficit = 0 := by
  have hTrace : ∃ q' : PairState G, WidthPreservingWordFold (Machine.swapFrame.compose pairGrowTick) q.word
      (List.replicate k G.directedHeader) q'.word ∧ q'.valid r D ∧ q'.deficit = 0 := by
    induction k generalizing q with
    | zero => exact ⟨q,.nil _,hq,Nat.eq_zero_of_le_zero hk⟩
    | succ k ih =>
      obtain ⟨next,hStep,hNext,hdef⟩ := runs_pairGrowTick q r D hq
      obtain ⟨q',hTrace,hValid,hComplete⟩ := ih next hNext (by omega)
      have hRun := Machine.runs_compose _ _ _ _ _ (Machine.runs_swapFrame q.word G.directedHeader) hStep
      exact ⟨q',by simpa only [List.replicate_succ] using WordFoldTrace.cons hRun (pairState_width q next) hTrace,hValid,hComplete⟩
  obtain ⟨q',h,hValid,hComplete⟩ := hTrace
  exact ⟨q',Machine.runs_foldWords _ _ _ _ h,hValid,hComplete⟩

end BoundedWeights
