module

public import Solution.Banks.CycleOrder
import Mathlib.Tactic

/-! A long cycle is detected by trying three consecutive edges and finding a return path. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS.Bank

variable {V : Type} (G : SimpleGraph V)

@[expose] def LongSeed (a b c d : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ a ≠ d ∧
  ∃ p : G.Walk d a, p.IsPath ∧ b ∉ p.support ∧ c ∉ p.support

theorem long_seed_cycle {a b c d : V} (h : LongSeed G a b c d) :
    ∃ p : G.Walk a a, p.IsCycle ∧ 4 ≤ p.length ∧ b ∈ p.support ∧ c ∈ p.support ∧ d ∈ p.support := by
  obtain ⟨hab,hbc,hcd,had,q,hq,hb,hc⟩ := h
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd q))
  have hTail : p.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    change (b :: c :: q.support).Nodup
    simp [hb,hc,hbc.ne,hq.support_nodup]
  have hLen : 4 ≤ p.length := by
    have hh : ¬ q.Nil := fun hp => had hp.eq.symm
    have hpos := SimpleGraph.Walk.not_nil_iff_lt_length.mp hh
    simp only [p,SimpleGraph.Walk.length_cons]
    omega
  have hp := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hTail,by omega⟩
  refine ⟨p,hp,hLen,?_,?_,?_⟩ <;> simp [p,q.start_mem_support]

theorem long_cycle_seed {a : V} (p : G.Walk a a) (hp : p.IsCycle) (hl : 4 ≤ p.length) :
    ∃ b c d, LongSeed G a b c d := by
  let q := p.drop 3
  have hNo (i : ℕ) (hi : 0 < i) (hi3 : i < 3) : p.getVert i ∉ q.support := by
    intro hm
    obtain ⟨j,hj,hEq⟩ := List.getElem_of_mem hm
    rw [SimpleGraph.Walk.support_getElem_eq_getVert,SimpleGraph.Walk.drop_getVert] at hEq
    have hN : j ≤ q.length := by
      rwa [SimpleGraph.Walk.length_support,Nat.lt_succ_iff] at hj
    have hBound : 3+j ≤ p.length := by
      simp only [q,SimpleGraph.Walk.drop_length] at hN
      omega
    have hh := hp.getVert_injOn (show i ∈ {i | 1 ≤ i ∧ i ≤ p.length} from ⟨by omega,by omega⟩)
      (show 3+j ∈ {i | 1 ≤ i ∧ i ≤ p.length} from ⟨by omega,hBound⟩) hEq.symm
    omega
  refine ⟨p.getVert 1,p.getVert 2,p.getVert 3,?_,p.adj_getVert_succ (i := 1) (by omega),
    p.adj_getVert_succ (i := 2) (by omega),?_,q,hp.isPath_drop (by decide),hNo 1 (by decide) (by decide),hNo 2 (by decide) (by decide)⟩
  · simpa only [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
  · intro hn
    have h := (hp.getVert_endpoint_iff (i := 3) (by omega)).mp hn.symm
    omega

theorem no_long_cycles_iff_no_seed : NoLongCycles G ↔ ∀ a b c d, ¬ LongSeed G a b c d := by
  constructor
  · intro h a b c d hh
    obtain ⟨p,hp,hl,_,_,_⟩ := long_seed_cycle G hh
    have he := h a p hp
    omega
  · intro h a p hp
    by_contra! hh
    obtain ⟨b,c,d,hs⟩ := long_cycle_seed G p hp (by omega)
    exact h a b c d hs

end WeightedECSS.Bank
