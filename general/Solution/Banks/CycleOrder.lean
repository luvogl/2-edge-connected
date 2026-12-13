module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Indexed cycles for extracting three-edge witnesses and contracting triangle blocks. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS.Bank

structure CycleOrder {V : Type} (G : SimpleGraph V) (n : ℕ) where
  vertex : ℕ → V
  length_ge : 3 ≤ n
  close : vertex n = vertex 0
  distinct : Set.InjOn vertex (Set.Iio n)
  adj : ∀ i < n, G.Adj (vertex i) (vertex (i+1))

namespace CycleOrder

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

@[expose] def ofWalk {v : V} (p : G.Walk v v) (hp : p.IsCycle) : CycleOrder G p.length where
  vertex := p.getVert
  length_ge := hp.three_le_length
  close := by simp
  distinct := fun _ hi _ hj => hp.getVert_injOn' (by simp at hi ⊢; omega) (by simp at hj ⊢; omega)
  adj := fun _ h => p.adj_getVert_succ h

private theorem toSupport_chain (c : CycleOrder G n) :
    ((List.ofFn fun i : Fin n => c.vertex i.val) ++ [c.vertex n]).IsChain G.Adj := by
  let L := List.ofFn fun i : Fin n => c.vertex i.val
  have he (i : ℕ) (hi : i < (L ++ [c.vertex n]).length) :
      (L ++ [c.vertex n])[i] = c.vertex i := by
    have hL : L.length = n := List.length_ofFn
    by_cases h : i < L.length
    · simp [List.getElem_append_left h,L]
    · have hEq : i = n := by simp only [List.length_append,List.length_singleton,hL] at hi; omega
      subst i
      simp only [List.getElem_append_right (by omega : L.length ≤ n),hL,Nat.sub_self,List.getElem_cons_zero]
  apply List.isChain_iff_getElem.mpr
  intro i hi
  change i+1 < (L ++ [c.vertex n]).length at hi
  have hi' : i < (L ++ [c.vertex n]).length := Nat.lt_trans (Nat.lt_succ_self _) hi
  rw [he i hi',he (i+1) hi]
  apply c.adj
  simpa only [List.length_append,List.length_singleton,L,List.length_ofFn,Nat.add_lt_add_iff_right] using hi

theorem exists_walk (c : CycleOrder G n) : ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n := by
  let L := (List.ofFn fun i : Fin n => c.vertex i.val) ++ [c.vertex n]
  have hne : L ≠ [] := by simp [L]
  have hV : L.head hne = L.getLast hne := by
    have hFn : (List.ofFn fun i : Fin n => c.vertex i.val) ≠ [] := by
      intro h
      have hh := congrArg List.length h
      simp only [List.length_ofFn,List.length_nil] at hh
      have := c.length_ge
      omega
    dsimp only [L]
    rw [List.head_append_of_ne_nil hFn,List.head_ofFn,List.getLast_append_singleton,c.close]
  let p := (SimpleGraph.Walk.ofSupport L hne c.toSupport_chain).copy rfl hV.symm
  have hLen : p.length = n := by
    simp [p,L]
  refine ⟨_,p,SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_,hLen ▸ c.length_ge⟩,hLen⟩
  have hNon : ¬p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (hLen.symm ▸ (by have := c.length_ge; omega : 0 < n))
  rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_dropLast hNon]
  simp only [p,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_ofSupport,L,List.dropLast_concat]
  apply List.nodup_ofFn_ofInjective
  intro i j h
  exact Fin.ext (c.distinct i.isLt j.isLt h)

end CycleOrder

@[expose] def NoLongCycles {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → p.length ≤ 3

theorem NoLongCycles.forbids_square {V : Type} {G : SimpleGraph V} (h : NoLongCycles G) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hp : p.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,by change 3 ≤ 4; decide⟩
    rw [SimpleGraph.Walk.isPath_def]
    change [b,c,d,a].Nodup
    simp [hab.ne.symm,hbc.ne,hcd.ne,hda.ne,hac.symm,hbd]
  have hh := h a p hp
  change 4 ≤ 3 at hh
  omega

end WeightedECSS.Bank
