module

public import Solution.Terminal.TableEncoding
public import Solution.Machines.FamilyEncoding
import Solution.Machines.Determinism
import Mathlib.Tactic

/-! A terminal record sorts by its distinct, fixed-width shore prefix. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private theorem record_order (G : Graph) (T : G.Terminal) (v w : Shore G) :
    terminalLE G T v w ↔ setWord v ≤ setWord w := by
  by_cases h : v = w
  · subst w; simp [terminalLE]
  · have hLen : (setWord v).length = (setWord w).length := by simp [setWord]
    have hMask : setWord v ≠ setWord w := fun he => h (setWord_injective he)
    have hRecord : G.terminalRecord T v ≠ G.terminalRecord T w := fun he => h (terminalRecord_injective G T he)
    rw [terminalLE,le_iff_lt_or_eq,le_iff_lt_or_eq,or_iff_left hMask,or_iff_left hRecord]
    unfold Graph.terminalRecord
    rw [List.append_lt_append_iff_of_length_eq hLen]
    simp [hMask]

theorem Graph.orderedTerminals_words (G : Graph) (T : G.Terminal) :
    (G.orderedTerminals T).map setWord = familyMasks T.blocks := by
  let enc : Shore G ↪ Word := ⟨setWord,setWord_injective⟩
  unfold Graph.orderedTerminals familyMasks
  exact Finset.map_sort enc T.blocks _ _ (fun v _ w _ => record_order G T v w)

end WeightedECSS
