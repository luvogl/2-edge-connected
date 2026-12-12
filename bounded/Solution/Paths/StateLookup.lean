module

public import Solution.Machines.Framing
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryLookups

/-! Read the layer and orientation assigned to a vertex. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def stateEntryWord (a : ℕ × Bool) : Word := natWord a.1 ++ [a.2]

private noncomputable def dropStateEntry : Machine := Machine.dropNatWord.compose Machine.dropBit

private lemma runs_dropStateEntry (a : ℕ × Bool) (tail : Word) :
    dropStateEntry.runs (stateEntryWord a ++ tail) tail := by
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_dropNatWord a.1 (a.2 :: tail))
    (Machine.runs_dropBit a.2 tail)
  simpa only [dropStateEntry,stateEntryWord,List.append_assoc,List.singleton_append] using h

private noncomputable def readStateEntry : Machine :=
  Machine.readNatWord.pairOutput (Machine.dropNatWord.compose Machine.firstBit)

private lemma runs_readStateEntry (a : ℕ × Bool) (tail : Word) :
    readStateEntry.runs (stateEntryWord a ++ tail) (frameWord (natWord a.1) [a.2]) := by
  simpa only [readStateEntry,stateEntryWord,List.append_assoc,List.singleton_append] using
    Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_readNatWord a.1 (a.2 :: tail))
      (Machine.runs_compose _ _ _ _ _ (Machine.runs_dropNatWord a.1 (a.2 :: tail)) (Machine.runs_firstBit a.2 tail))

noncomputable def Machine.stateAtVertex : Machine := (skipCounted dropStateEntry).compose readStateEntry

theorem Machine.runs_stateAtVertex (G : Graph) {l : ℕ} (s : G.levelState l) (v : V G) :
    let a := s (G.comp v)
    Machine.stateAtVertex.runs (frameWord (List.replicate v.val true) (G.stateWord s))
      (frameWord (natWord a.1.val) [a.2]) := by
  let coords := List.ofFn fun u : V G => let a := s (G.comp u); (a.1.val,a.2)
  have h₀ := runs_skipCounted dropStateEntry stateEntryWord runs_dropStateEntry coords [] v.val (by simp [coords])
  have hLen : v.val < coords.length := by simp [coords]
  have hWord : coords.flatMap stateEntryWord = G.stateWord s := by
    simp only [coords,stateEntryWord,Graph.stateWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  simp only [List.append_nil] at h₀
  rw [hWord,List.drop_eq_getElem_cons hLen,List.flatMap_cons] at h₀
  have h₁ := runs_readStateEntry coords[v.val] ((coords.drop (v.val+1)).flatMap stateEntryWord)
  simp only [coords,List.getElem_ofFn,Fin.eta] at h₀
  simp only [coords,List.getElem_ofFn,Fin.eta] at h₁
  exact Machine.runs_compose _ _ _ _ _ h₀ h₁

end BoundedWeights
