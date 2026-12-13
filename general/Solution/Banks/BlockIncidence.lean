module

public import Solution.Banks.CycleOrder
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! With long cycles removed, bridge and triangle blocks have an acyclic incidence graph. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

variable {V : Type} (G : SimpleGraph V)

def IsBlock (S : Finset V) : Prop :=
  G.IsNClique 3 S ∨ G.IsNClique 2 S ∧ ∀ T, G.IsNClique 3 T → ¬ S ⊆ T

theorem IsBlock.clique {G : SimpleGraph V} {S : Finset V} (h : IsBlock G S) : G.IsClique (S : Set V) :=
  h.elim SimpleGraph.IsNClique.isClique (fun h => h.1.isClique)

theorem IsBlock.card_two_or_three {G : SimpleGraph V} {S : Finset V} (h : IsBlock G S) : S.card = 2 ∨ S.card = 3 :=
  h.elim (fun h => Or.inr h.card_eq) (fun h => Or.inl h.1.card_eq)

theorem triangle_is_block {S : Finset V} (h : G.IsNClique 3 S) : IsBlock G S :=
  Or.inl h

theorem adjacent_in_block {a b : V} (hab : G.Adj a b) :
    ∃ S, IsBlock G S ∧ a ∈ S ∧ b ∈ S := by
  classical
  by_cases h : ∃ T : Finset V, G.IsNClique 3 T ∧ ({a,b} : Finset V) ⊆ T
  · obtain ⟨T,hT,hAB⟩ := h
    exact ⟨T,Or.inl hT,hAB (mem_insert_self _ _),hAB (mem_insert_of_mem (mem_singleton_self _))⟩
  · refine ⟨{a,b},Or.inr ⟨?_,fun T hT hSub => h ⟨T,hT,hSub⟩⟩,mem_insert_self _ _,
      mem_insert_of_mem (mem_singleton_self _)⟩
    exact ⟨by simpa only [coe_insert,coe_singleton] using SimpleGraph.isClique_pair.mpr (fun _ => hab),
      by simp [hab.ne]⟩

theorem blocks_eq_of_shared_pair (hG : NoLongCycles G) {S T : Finset V} (hS : IsBlock G S) (hT : IsBlock G T)
    {a b : V} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S) (haT : a ∈ T) (hbT : b ∈ T) : S = T := by
  classical
  have hs : ({a,b} : Finset V) ⊆ S := insert_subset haS (singleton_subset_iff.mpr hbS)
  have ht : ({a,b} : Finset V) ⊆ T := insert_subset haT (singleton_subset_iff.mpr hbT)
  have hCard : ({a,b} : Finset V).card = 2 := by simp [hab]
  have hTwo (B : Finset V) (hB : B.card = 2) (hAB : ({a,b} : Finset V) ⊆ B) : B = {a,b} :=
    (eq_of_subset_of_card_le hAB (by omega)).symm
  rcases hS with hS | ⟨hS,hNS⟩ <;> rcases hT with hT | ⟨hT,hNT⟩
  · by_contra hn
    obtain ⟨c,hcS,hc⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b} : Finset V).card < S.card by rw [hCard,hS.card_eq]; decide)
    obtain ⟨d,hdT,hd⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b} : Finset V).card < T.card by rw [hCard,hT.card_eq]; decide)
    have hcA : c ≠ a := fun e => hc (e.symm ▸ mem_insert_self _ _)
    have hcB : c ≠ b := fun e => hc (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hdA : d ≠ a := fun e => hd (e.symm ▸ mem_insert_self _ _)
    have hdB : d ≠ b := fun e => hd (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hcd : c ≠ d := by
      intro hq
      have hU (B : Finset V) (hB : B.card = 3) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) :
          B = {c,a,b} := by
        apply Eq.symm
        apply eq_of_subset_of_card_le (insert_subset hc (insert_subset ha (singleton_subset_iff.mpr hb)))
        simpa [hcA,hcB,hab] using hB.le
      exact hn ((hU S hS.card_eq haS hbS hcS).trans (hU T hT.card_eq haT hbT (hq.symm ▸ hdT)).symm)
    exact hG.forbids_square (hS.isClique hcS haS hcA) (hT.isClique haT hdT hdA.symm)
      (hT.isClique hdT hbT hdB) (hS.isClique hbS hcS hcB.symm) hcd hab
  · have hEq := hTwo T hT.card_eq ht
    exact (hNT S hS (hEq.symm ▸ hs)).elim
  · have hEq := hTwo S hS.card_eq hs
    exact (hNS T hT (hEq.symm ▸ ht)).elim
  · exact (hTwo S hS.card_eq hs).trans (hTwo T hT.card_eq ht).symm

abbrev Block (G : SimpleGraph V) := {S : Finset V // IsBlock G S}

@[expose] def blockIncidence : SimpleGraph (V ⊕ Block G) where
  Adj u v := match u,v with
    | .inl a,.inr S => a ∈ S.val
    | .inr S,.inl a => a ∈ S.val
    | _,_ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

private theorem incidence_flip {u v : V ⊕ Block G} (h : (blockIncidence G).Adj u v) :
    v.isLeft = !u.isLeft := by
  cases u <;> cases v <;> first | exact h.elim | rfl

private theorem incidence_parity {n : ℕ} (c : CycleOrder (blockIncidence G) n) {a : V}
    (hStart : c.vertex 0 = Sum.inl a) (i : ℕ) (hi : i ≤ n) :
    (c.vertex i).isLeft = decide (i%2 = 0) := by
  induction i with
  | zero => simp [hStart]
  | succ i ih =>
    rw [incidence_flip G (c.adj i (by omega)),ih (by omega)]
    by_cases h : i%2 = 0
    · have h' : (i+1)%2 ≠ 0 := by omega
      simp [h,h']
    · have h' : (i+1)%2 = 0 := by omega
      simp [h,h']

private theorem incidence_no_cycle_from_left (hG : NoLongCycles G) {n : ℕ}
    (c : CycleOrder (blockIncidence G) n) {root : V} (hStart : c.vertex 0 = Sum.inl root) : False := by
  let k := n/2
  have heven : n%2 = 0 := by
    have hh := incidence_parity G c hStart n le_rfl
    rwa [c.close,hStart,Sum.isLeft_inl,eq_comm (a := true),decide_eq_true_eq] at hh
  have hk : n = 2*k := by omega
  have h3 := c.length_ge
  have h2 : 2 ≤ k := by omega
  let a (i : ℕ) : V := match c.vertex (2*i) with | .inl u => u | .inr _ => root
  let B (i : ℕ) : Finset V := match c.vertex (2*i+1) with | .inl _ => ∅ | .inr S => S.val
  have ha (i : ℕ) (hi : i ≤ k) : c.vertex (2*i) = Sum.inl (a i) := by
    have h := incidence_parity G c hStart (2*i) (by omega)
    simp only [Nat.mul_mod_right,decide_true] at h
    obtain ⟨z,hz⟩ := Sum.isLeft_iff.mp h
    simp [a,hz]
  have hb (i : ℕ) (hi : i < k) : ∃ h : IsBlock G (B i), c.vertex (2*i+1) = Sum.inr ⟨B i,h⟩ := by
    have h := incidence_parity G c hStart (2*i+1) (by omega)
    have hOdd : (2*i+1)%2 ≠ 0 := by omega
    rw [decide_eq_false hOdd] at h
    obtain ⟨S,hS⟩ := Sum.isRight_iff.mp (Sum.isLeft_eq_false.mp h)
    simpa only [B,hS] using (show ∃ h : IsBlock G S.val, c.vertex (2*i+1) = Sum.inr ⟨S.val,h⟩ from ⟨S.property,hS⟩)
  have hClose : a k = a 0 := by
    apply Sum.inl.inj (β := Block G)
    rw [← ha k le_rfl,← ha 0 (Nat.zero_le k),← hk, c.close, Nat.mul_zero]
  have hInj : Set.InjOn a (Set.Iio k) := by
    intro i hi j hj h
    have hi' : i < k := hi
    have hj' : j < k := hj
    have hh : c.vertex (2*i) = c.vertex (2*j) := by rw [ha i hi'.le,ha j hj'.le,h]
    have he := c.distinct (show 2*i < n by omega) (show 2*j < n by omega) hh
    omega
  have hBInj : Set.InjOn B (Set.Iio k) := by
    intro i hi j hj h
    have hi' : i < k := hi
    have hj' : j < k := hj
    obtain ⟨hBi,hiB⟩ := hb i hi'
    obtain ⟨hBj,hjB⟩ := hb j hj'
    have hEq : (⟨B i,hBi⟩ : Block G) = ⟨B j,hBj⟩ := Subtype.ext h
    have hh : c.vertex (2*i+1) = c.vertex (2*j+1) := by rw [hiB,hjB,hEq]
    have he := c.distinct (show 2*i+1 < n by omega) (show 2*j+1 < n by omega) hh
    omega
  have hMembers (i : ℕ) (hi : i < k) : IsBlock G (B i) ∧ a i ∈ B i ∧ a (i+1) ∈ B i := by
    obtain ⟨h,hB⟩ := hb i hi
    have h1 := c.adj (2*i) (by omega : 2*i < n)
    rw [ha i hi.le,hB] at h1
    have h2 := c.adj (2*i+1) (by omega : 2*i+1 < n)
    rw [hB,show 2*i+1+1 = 2*(i+1) by omega,ha (i+1) (by omega)] at h2
    exact ⟨h,h1,h2⟩
  have hNext (i : ℕ) (hi : i < k) : a i ≠ a (i+1) := by
    intro h
    by_cases hh : i+1 < k
    · have he := hInj hi hh h
      omega
    · have hEq : i+1 = k := by omega
      rw [hEq,hClose] at h
      have he := hInj hi (show 0 < k by omega) h
      omega
  have hAdj (i : ℕ) (hi : i < k) : G.Adj (a i) (a (i+1)) :=
    (hMembers i hi).1.clique (hMembers i hi).2.1 (hMembers i hi).2.2 (hNext i hi)
  by_cases hk' : k = 2
  · have hA := hMembers 0 (by omega)
    have hB := hMembers 1 (by omega)
    have hA0 : a 0 ∈ B 1 := by
      have hh := hB.2.2
      have hEnd : a (1+1) = a 0 := (congrArg a hk'.symm).trans hClose
      rwa [hEnd] at hh
    have he := blocks_eq_of_shared_pair G hG hA.1 hB.1 (hNext 0 (by omega)) hA.2.1 hA.2.2 hA0 hB.2.1
    have hf := hBInj (show 0 < k by omega) (show 1 < k by omega) he
    omega
  · by_cases hk'' : k = 3
    · have hA := hMembers 0 (by omega)
      have hB := hMembers 1 (by omega)
      have hLast : G.Adj (a 2) (a 0) := by
        have hh := hAdj 2 (by omega)
        have hEnd : a (2+1) = a 0 := (congrArg a hk''.symm).trans hClose
        rwa [hEnd] at hh
      have hT : IsBlock G ({a 0,a 1,a 2} : Finset V) :=
        Or.inl (SimpleGraph.is3Clique_triple_iff.mpr ⟨hAdj 0 (by omega),hLast.symm,hAdj 1 (by omega)⟩)
      have heA := blocks_eq_of_shared_pair G hG hA.1 hT (hNext 0 (by omega)) hA.2.1 hA.2.2
        (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
      have heB := blocks_eq_of_shared_pair G hG hB.1 hT (hNext 1 (by omega)) hB.2.1 hB.2.2
        (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hf := hBInj (show 0 < k by omega) (show 1 < k by omega) (heA.trans heB.symm)
      omega
    · have hCycle : CycleOrder G k := ⟨a,by omega,hClose,hInj,hAdj⟩
      obtain ⟨v,p,hp,hLen⟩ := hCycle.exists_walk
      have hh := hG v p hp
      omega

theorem block_incidence_acyclic (hG : NoLongCycles G) : (blockIncidence G).IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_not_isCycle.mpr
  intro start w hw
  cases start with
  | inl v =>
    exact incidence_no_cycle_from_left G hG (root := v) (CycleOrder.ofWalk w hw) (by simp [CycleOrder.ofWalk])
  | inr S =>
    have h := incidence_flip G (w.adj_snd hw.not_nil)
    have hmem : w.snd ∈ w.support := w.getVert_mem_support 1
    obtain ⟨v,hv⟩ := Sum.isLeft_iff.mp (by simpa using h)
    have hm : Sum.inl v ∈ w.support := hv ▸ hmem
    let rot := w.rotate (Sum.inl v) hm
    have hr : rot.IsCycle := (SimpleGraph.Walk.isCycle_rotate hm).mpr hw
    exact incidence_no_cycle_from_left G hG (root := v) (CycleOrder.ofWalk rot hr) (by simp [CycleOrder.ofWalk])

end WeightedECSS.Bank
