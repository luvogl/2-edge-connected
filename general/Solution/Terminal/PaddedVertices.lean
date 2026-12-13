module

public import Solution.Terminal.PaddedMass
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Distinguish active slots, isolated padding slots, and extra private pairs. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal)

@[expose] def paddingVertex (hT : G.terminalOK T) :
    ({e : E G // e ∉ T.labels} × Bool) ↪ V (paddedGadget T hT) :=
  ⟨fun (e,b) => paddedPrivate T e.val b,fun (e,b) (f,c) h => by
    have hh : 2*((G.orderedTerminals T).length+1+e.val.val)+(if b then 1 else 0) =
        2*((G.orderedTerminals T).length+1+f.val.val)+(if c then 1 else 0) := congrArg Fin.val h
    have hv : e.val.val = f.val.val := by cases b <;> cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hh <;> omega
    have hb : b = c := by cases b <;> cases c <;> simp_all <;> omega
    exact Prod.ext (Subtype.ext (Fin.ext hv)) hb⟩

@[expose] def ghostSlots (hT : G.terminalOK T) : Shore (paddedGadget T hT) :=
  (univ.map (paddedVertexEmbedding T hT) ∪ univ.map (paddingVertex T hT))ᶜ

theorem padded_slots_private_ne (i : Fin ((G.orderedTerminals T).length+1)) (j : Fin 2) (e : E G) (b : Bool) :
    paddedSlot T i j ≠ paddedPrivate T e b := by
  intro he
  have hh := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  simp only [paddedSlot,paddedPrivate] at hh
  omega

theorem padded_private_injective : Function.Injective (fun a : E G × Bool => paddedPrivate T a.1 a.2) := by
  intro a b h
  obtain ⟨e,side⟩ := a
  obtain ⟨f,side'⟩ := b
  have hh : 2*((G.orderedTerminals T).length+1+e.val)+(if side then 1 else 0) =
      2*((G.orderedTerminals T).length+1+f.val)+(if side' then 1 else 0) := congrArg Fin.val h
  have hv : e.val = f.val := by cases side <;> cases side' <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hh <;> omega
  have hb : side = side' := by cases side <;> cases side' <;> simp_all <;> omega
  exact Prod.ext (Fin.ext hv) hb

theorem padded_vertex_disjoint (hT : G.terminalOK T) :
    Disjoint (univ.map (paddedVertexEmbedding T hT)) (univ.map (paddingVertex T hT)) := by
  apply disjoint_left.mpr
  intro z hA hB
  obtain ⟨a,_,rfl⟩ := mem_map.mp hA
  obtain ⟨⟨e,b⟩,_,hEq⟩ := mem_map.mp hB
  rcases a with ⟨v,j⟩ | ⟨f,c⟩
  · exact padded_slots_private_ne T _ _ _ _ hEq.symm
  · have he := padded_private_injective T (a₁ := (e.val,b)) (a₂ := (f.val,c)) hEq
    have hf : e.val = f.val := congrArg Prod.fst he
    exact e.property (hf.symm ▸ f.property)

@[expose] def paddedError (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (z : V (paddedGadget T hT)) : ℚ :=
  ∑ v : TerminalGadgetVertex T, if paddedVertex T hT v = z then G.terminalGadgetError T x r v else 0

@[expose] def paddedTestError (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (z : V (paddedGadget T hT)) : ℚ :=
  paddedError T hT x r z + if z ∈ ghostSlots T hT then 1 else 0

theorem paddedError_on_vertex (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (v : TerminalGadgetVertex T) :
    paddedError T hT x r (paddedVertex T hT v) = G.terminalGadgetError T x r v := by
  unfold paddedError
  simp only [(paddedVertex_injective T hT).eq_iff]
  rw [sum_eq_single v]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem padded_error_preimage (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (S : Shore (paddedGadget T hT)) :
    (∑ z ∈ S, paddedError T hT x r z) = ∑ v ∈ paddedActiveShore T hT S, G.terminalGadgetError T x r v := by
  unfold paddedError
  rw [sum_comm]
  have h (v : TerminalGadgetVertex T) :
      (∑ z ∈ S, if paddedVertex T hT v = z then G.terminalGadgetError T x r v else 0) =
        if v ∈ paddedActiveShore T hT S then G.terminalGadgetError T x r v else 0 := by
    simp only [paddedActiveShore_mem]
    by_cases hz : paddedVertex T hT v ∈ S
    · rw [ite_eq_left hz,sum_eq_single (paddedVertex T hT v)]
      · simp
      · intro w _ hw
        simp [Ne.symm hw]
      · simp [hz]
    · rw [ite_eq_right hz]
      exact sum_eq_zero fun w hw => ite_eq_right (fun (he : paddedVertex T hT v = w) => hz (he.symm ▸ hw))
  simp_rw [h]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem padded_ghost_degree_zero (hT : G.terminalOK T) (y : Guide G) (hy : ∀ e ∉ T.labels, y e = 0)
    (z : V (paddedGadget T hT)) (hz : z ∈ ghostSlots T hT) :
    (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y) ((paddedGadget T hT).cut univ {z}) = 0 := by
  have hActive : paddedActiveShore T hT {z} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have he : paddedVertex T hT v = z := mem_singleton.mp (mem_preimage.mp hv)
    exact (mem_compl.mp hz) (mem_union_left _ (mem_map.mpr ⟨v,mem_univ _,he⟩))
  have hPad : (univ.filter fun e => paddedExtraCrosses T {z} e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hh := (mem_filter.mp he).2
    have hNo (b : Bool) : paddedPrivate T e.val b ∉ ({z} : Shore (paddedGadget T hT)) := by
      intro h
      exact (mem_compl.mp hz) (mem_union_right _ (mem_map.mpr ⟨(e,b),mem_univ _,mem_singleton.mp h⟩))
    exact hh (Iff.intro (fun h => (hNo false h).elim) (fun h => (hNo true h).elim))
  rw [padded_cut_mass T hT y hy,hActive,hPad]
  simp [terminalGadgetCut]

set_option maxHeartbeats 850000 in
theorem padded_vertex_degree (hT : G.terminalOK T) (y : Guide G) (hy : ∀ e ∉ T.labels, y e = 0)
    (hDegree : ∀ v ∈ T.blocks, G.terminalDegree T y v ≤ (T.demand v : ℚ))
    (z : V (paddedGadget T hT)) :
    (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y) ((paddedGadget T hT).cut univ {z}) ≤ 1 := by
  by_cases hg : z ∈ ghostSlots T hT
  · rw [padded_ghost_degree_zero T hT y hy z hg]
    norm_num
  have hCases : z ∈ univ.map (paddedVertexEmbedding T hT) ∨ z ∈ univ.map (paddingVertex T hT) := by
    simpa only [ghostSlots,mem_compl,not_not,mem_union] using hg
  rcases hCases with hActive | hExtra
  · obtain ⟨v,_,rfl⟩ := mem_map.mp hActive
    have hActive : paddedActiveShore T hT {paddedVertex T hT v} = {v} := by
      ext w
      exact (mem_preimage.trans mem_singleton).trans
        ((paddedVertex_injective T hT).eq_iff.trans mem_singleton.symm)
    have hPad : (univ.filter fun e => paddedExtraCrosses T {paddedVertex T hT v} e) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hh := (mem_filter.mp he).2
      have hn (b : Bool) : paddedPrivate T e.val b ∉ ({paddedVertex T hT v} : Shore (paddedGadget T hT)) := by
        intro h
        exact disjoint_left.mp (padded_vertex_disjoint T hT)
          (mem_map.mpr ⟨v,mem_univ _,rfl⟩) (mem_map.mpr ⟨(e,b),mem_univ _,mem_singleton.mp h⟩)
      exact hh (Iff.intro (fun h => (hn false h).elim) (fun h => (hn true h).elim))
    change (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y)
      ((paddedGadget T hT).cut univ {paddedVertex T hT v}) ≤ (1 : ℚ)
    rw [padded_cut_mass T hT y hy,hActive,hPad,card_empty,Nat.cast_zero,add_zero]
    rcases v with ⟨v,j⟩ | v
    · rw [singleton_slot_cut]
      exact div_le_one_of_le₀ (hDegree v v.property) (Nat.cast_nonneg _)
    · rw [singleton_private_cut]
  · obtain ⟨⟨e,b⟩,_,rfl⟩ := mem_map.mp hExtra
    have hActive : paddedActiveShore T hT {paddedPrivate T e.val b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have he := mem_singleton.mp (mem_preimage.mp hv)
      exact disjoint_left.mp (padded_vertex_disjoint T hT)
        (mem_map.mpr ⟨v,mem_univ _,he⟩) (mem_map.mpr ⟨(e,b),mem_univ _,rfl⟩)
    have hPad : (univ.filter fun f => paddedExtraCrosses T {paddedPrivate T e.val b} f).card ≤ 1 := by
      apply card_le_one.mpr
      intro f hf g hg
      have h (j : {e : E G // e ∉ T.labels}) (hj : paddedExtraCrosses T {paddedPrivate T e.val b} j) : j = e := by
        have hOr : paddedPrivate T j.val false ∈ ({paddedPrivate T e.val b} : Shore (paddedGadget T hT)) ∨
            paddedPrivate T j.val true ∈ ({paddedPrivate T e.val b} : Shore (paddedGadget T hT)) := by
          unfold paddedExtraCrosses at hj
          tauto
        rcases hOr with hn | hn
        · exact Subtype.ext (congrArg Prod.fst (padded_private_injective T (a₁ := (j.val,false)) (a₂ := (e.val,b)) (mem_singleton.mp hn)))
        · exact Subtype.ext (congrArg Prod.fst (padded_private_injective T (a₁ := (j.val,true)) (a₂ := (e.val,b)) (mem_singleton.mp hn)))
      exact (h f (mem_filter.mp hf).2).trans (h g (mem_filter.mp hg).2).symm
    change (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y)
      ((paddedGadget T hT).cut univ {paddedPrivate T e.val b}) ≤ (1 : ℚ)
    rw [padded_cut_mass T hT y hy,hActive]
    simpa [terminalGadgetCut] using (show (((univ.filter fun f => paddedExtraCrosses T {paddedPrivate T e.val b} f).card : ℕ) : ℚ) ≤ 1 by
      exact_mod_cast hPad)

end WeightedECSS.Graph
