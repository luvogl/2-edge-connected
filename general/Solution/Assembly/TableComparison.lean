module

public import Solution.Assembly.PoolFold
public import Solution.Assembly.LocalComparison
import Mathlib.Tactic

/-! Each layer has the good comparison states from every smaller
cluster available before its first key is processed. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly.ComparisonData
open Graph

variable {a : AssemblyBase} (c : ComparisonData a)

lemma advance_witness (p : StatePool a) (k : a.Task) (hPrev : c.previous p k.val.cluster)
    (hGood : c.good k.val.cluster) (hN : 2 ≤ k.val.cluster.card)
    (hX : k.val.exits = a.G.cut c.O k.val.cluster) :
    c.witness (p.advance c.L k) k.val.cluster := by
  let h := c.comparison_valid p k hGood hN hX
  have hh := c.local_bound p k hPrev h hGood hX
  let H := (LocalAssembly.offer (p.frontier k h) c.L).bought
  let t := k.val.state H
  have hM : t ∈ (p.advance c.L k).table := by
    unfold StatePool.advance
    rw [dite_eq_left h,dite_eq_left hh.1]
    exact List.mem_append_right _ List.mem_cons_self
  exact ⟨t,hM,rfl,hX,hh.2⟩

lemma advance_previous (p : StatePool a) (j : a.Task) {C : Shore a.G}
    (h : c.previous p C) : c.previous (p.advance c.L j) C := by
  intro F hF hs hn hg
  obtain ⟨t,ht,hCl,hE,hC⟩ := h F hF hs hn hg
  exact ⟨t,p.advance_keep c.L j ht,hCl,hE,hC⟩

lemma run_witness (p : StatePool a) (l : List a.Task) {k : a.Task} (hk : k ∈ l)
    (hPrev : c.previous p k.val.cluster) (hGood : c.good k.val.cluster) (hN : 2 ≤ k.val.cluster.card)
    (hX : k.val.exits = a.G.cut c.O k.val.cluster) :
    c.witness (p.run c.L l) k.val.cluster := by
  induction l generalizing p with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp hk with rfl | hk'
    · obtain ⟨t,ht,hF,hE,hCost⟩ := c.advance_witness p k hPrev hGood hN hX
      exact ⟨t,(p.advance c.L k).run_keep c.L l ht,hF,hE,hCost⟩
    · exact ih (p.advance c.L j) hk' (c.advance_previous p j hPrev)

lemma through_witness (n : ℕ) {C : Shore a.G} (hC : C ∈ a.G.clusters a.d) (hGood : c.good C)
    (hN : 2 ≤ C.card) (hLess : C.card < n) :
    c.witness (a.through c.L n) C := by
  induction n generalizing C with
  | zero => omega
  | succ n ih =>
    rw [a.through_succ]
    by_cases h : C.card < n
    · obtain ⟨t,ht,hCl,hE,hCost⟩ := ih hC hGood hN h
      exact ⟨t,(a.through c.L n).run_keep c.L _ ht,hCl,hE,hCost⟩
    · have hEq : C.card = n := by omega
      let k : a.Task := ⟨⟨C,a.G.cut c.O C⟩,hC⟩
      have hCard : (a.G.cut c.O C).card ≤ 2 := hGood.elim (fun h => by simp [h,cut])
        (fun h => h.1.le)
      have hk : k ∈ a.tasksAt n := a.mem_tasksAt.mpr (a.atSize_mem.mpr ⟨hC,hEq,hCard⟩)
      have hPrev : c.previous (a.through c.L n) C := by
        intro F hF hSF hFN hFG
        exact ih hF hFG hFN ((card_lt_card hSF).trans_eq hEq)
      exact c.run_witness (a.through c.L n) (a.tasksAt n) hk hPrev hGood hN rfl

lemma root_witness (hN : 2 ≤ a.G.n) : c.witness (a.complete c.L) univ := by
  rw [a.complete_through]
  exact c.through_witness _ c.root_mem (Or.inl rfl) (by rwa [card_univ,Fintype.card_fin])
    (by simp)

end WeightedECSS.Assembly.ComparisonData
