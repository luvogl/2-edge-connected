module

public import Solution.Machines.IndexedBatches
import Solution.Machines.BitFolds
import Solution.Machines.Composition

/-! Quantify a bit-valued indexed query over all labels in a unary range. -/

public section
set_option autoImplicit false

namespace BoundedWeights

noncomputable def Machine.indexedAll (m : Machine) : Machine := (Machine.indexedBatch m).compose Machine.allBits

theorem Machine.runs_indexedAll (m : Machine) (n : ℕ) (w : Word) (p : Fin n → Prop)
    [DecidablePred p] [Decidable (∀ i, p i)]
    (h : ∀ i, m.runs (frameWord (List.replicate i.val true) w) [decide (p i)]) :
    (Machine.indexedAll m).runs (frameWord (List.replicate n true) w) [decide (∀ i, p i)] := by
  have hf := Machine.runs_indexedBatch m n w _ h
  rw [flatten_ofFn_singleton] at hf
  have ha := Machine.runs_allBits (List.ofFn fun i => decide (p i))
  have he : (List.ofFn fun i => decide (p i)).all id = decide (∀ i, p i) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,decide_eq_true_eq]
    simp only [List.mem_ofFn,id_eq]
    exact ⟨fun hp i => of_decide_eq_true (hp _ ⟨i,rfl⟩),fun hp _ ⟨i,hi⟩ => hi ▸ decide_eq_true (hp i)⟩
  rw [he] at ha
  exact Machine.runs_compose _ _ _ _ _ hf ha

noncomputable def Machine.indexedExists (m : Machine) : Machine := (Machine.indexedBatch m).compose Machine.anyBit

theorem Machine.runs_indexedExists (m : Machine) (n : ℕ) (w : Word) (p : Fin n → Prop)
    [DecidablePred p] [Decidable (∃ i, p i)]
    (h : ∀ i, m.runs (frameWord (List.replicate i.val true) w) [decide (p i)]) :
    (Machine.indexedExists m).runs (frameWord (List.replicate n true) w) [decide (∃ i, p i)] := by
  have hf := Machine.runs_indexedBatch m n w _ h
  rw [flatten_ofFn_singleton] at hf
  have ha := Machine.runs_anyBit (List.ofFn fun i => decide (p i))
  have he : (List.ofFn fun i => decide (p i)).any id = decide (∃ i, p i) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,decide_eq_true_eq]
    simp only [List.mem_ofFn,id_eq]
    exact ⟨fun ⟨_,⟨i,hi⟩,hp⟩ => ⟨i,of_decide_eq_true (hi.symm ▸ hp)⟩,
      fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,decide_eq_true hi⟩⟩
  rw [he] at ha
  exact Machine.runs_compose _ _ _ _ _ hf ha

end BoundedWeights
