module

public import Solution.Terminal.PaddedVertices
import Mathlib.Tactic

/-! Read the odd-cut error at each kind of fixed-layout vertex. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal)

private theorem paddedSlot_eq_iff (i j : Fin ((G.orderedTerminals T).length+1)) (b c : Fin 2) :
    paddedSlot T i b = paddedSlot T j c ↔ i = j ∧ b = c := by
  constructor
  · intro h
    have hh := congrArg Fin.val h
    have hb := b.isLt
    have hc := c.isLt
    simp only [paddedSlot] at hh
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem padded_ghost_at_slot (hT : G.terminalOK T) (v : TerminalBlock T) (j : Fin 2)
    (hj : ¬ j.val < T.demand v) :
    paddedSlot T (terminalBlockIndex T v).castSucc j ∈ ghostSlots T hT := by
  apply mem_compl.mpr
  rw [mem_union]
  intro hu
  rcases hu with hu | hu
  · obtain ⟨u,_,h⟩ := mem_map.mp hu
    rcases u with ⟨u,i⟩ | ⟨e,b⟩
    · change paddedSlot T (terminalBlockIndex T u).castSucc (i.castLE (terminalSlot_bound T hT u)) = _ at h
      obtain ⟨hU,hI⟩ := (paddedSlot_eq_iff T _ _ _ _).mp h
      have hB : u = v := terminalBlockIndex_injective T (Fin.castSucc_injective _ hU)
      subst u
      exact hj (congrArg Fin.val hI ▸ i.isLt)
    · exact padded_slots_private_ne T _ _ _ _ h.symm
  · obtain ⟨⟨e,b⟩,_,h⟩ := mem_map.mp hu
    exact padded_slots_private_ne T _ _ _ _ h.symm

theorem padded_ghost_at_dummy (hT : G.terminalOK T) (j : Fin 2) :
    paddedSlot T (Fin.last _) j ∈ ghostSlots T hT := by
  apply mem_compl.mpr
  rw [mem_union]
  intro hu
  rcases hu with hu | hu
  · obtain ⟨u,_,h⟩ := mem_map.mp hu
    rcases u with ⟨u,i⟩ | ⟨e,b⟩
    · change paddedSlot T (terminalBlockIndex T u).castSucc (i.castLE (terminalSlot_bound T hT u)) = _ at h
      have hi := (terminalBlockIndex T u).isLt
      have hv := congrArg Fin.val ((paddedSlot_eq_iff T _ _ _ _).mp h).1
      simp only [Fin.val_castSucc,Fin.val_last] at hv
      omega
    · exact padded_slots_private_ne T _ _ _ _ h.symm
  · obtain ⟨⟨e,b⟩,_,h⟩ := mem_map.mp hu
    exact padded_slots_private_ne T _ _ _ _ h.symm

theorem paddedError_on_ghost (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (z : V (paddedGadget T hT)) (hz : z ∈ ghostSlots T hT) : paddedError T hT x r z = 0 := by
  apply sum_eq_zero
  intro v _
  exact ite_eq_right (fun h => (mem_compl.mp hz) (mem_union_left _ (mem_map.mpr ⟨v,mem_univ _,h⟩)))

theorem padded_test_error_slot (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (v : TerminalBlock T) (j : Fin 2) :
    paddedTestError T hT x r (paddedSlot T (terminalBlockIndex T v).castSucc j) =
      if j.val < T.demand v then G.terminalSlotError T x r v else 1 := by
  by_cases hj : j.val < T.demand v
  · let i : Fin (T.demand v) := ⟨j.val,hj⟩
    let a : TerminalGadgetVertex T := Sum.inl ⟨v,i⟩
    have he : paddedSlot T (terminalBlockIndex T v).castSucc j = paddedVertex T hT a := rfl
    have hz : paddedVertex T hT a ∉ ghostSlots T hT := fun h =>
      (mem_compl.mp h) (mem_union_left _ (mem_map.mpr ⟨a,mem_univ _,rfl⟩))
    simp only [he,paddedTestError,paddedError_on_vertex,hz,ite_false,add_zero,hj,ite_true,a,terminalGadgetError]
  · have hG := padded_ghost_at_slot T hT v j hj
    simp only [paddedTestError,hG,ite_true,paddedError_on_ghost T hT x r _ hG,zero_add,hj,ite_false]

theorem padded_test_error_dummy (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ) (j : Fin 2) :
    paddedTestError T hT x r (paddedSlot T (Fin.last _) j) = 1 := by
  have hG := padded_ghost_at_dummy T hT j
  simp only [paddedTestError,hG,ite_true,paddedError_on_ghost T hT x r _ hG,zero_add]

theorem padded_test_error_private (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ) (e : E G) (b : Bool) :
    paddedTestError T hT x r (paddedPrivate T e b) = 0 := by
  by_cases he : e ∈ T.labels
  · let a : TerminalGadgetVertex T := Sum.inr (⟨e,he⟩,b)
    have hZ : paddedVertex T hT a ∉ ghostSlots T hT := fun h =>
      (mem_compl.mp h) (mem_union_left _ (mem_map.mpr ⟨a,mem_univ _,rfl⟩))
    change paddedTestError T hT x r (paddedVertex T hT a) = _
    simp only [paddedTestError,paddedError_on_vertex,hZ,ite_false,add_zero,a,terminalGadgetError]
  · have hz : paddedPrivate T e b ∉ ghostSlots T hT := fun h =>
      (mem_compl.mp h) (mem_union_right _ (mem_map.mpr ⟨(⟨e,he⟩,b),mem_univ _,rfl⟩))
    have hC (a : TerminalGadgetVertex T) : paddedVertex T hT a ≠ paddedPrivate T e b := by
      intro h
      exact disjoint_left.mp (padded_vertex_disjoint T hT)
        (mem_map.mpr ⟨a,mem_univ _,h⟩) (mem_map.mpr ⟨(⟨e,he⟩,b),mem_univ _,rfl⟩)
    simp only [paddedTestError,hz,ite_false,add_zero,paddedError,hC,sum_const_zero]

end WeightedECSS.Graph
