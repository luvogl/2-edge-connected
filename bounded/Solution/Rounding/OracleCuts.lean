module

public import Solution.Rounding.OracleCutNetwork
import Solution.Flow.EnteringArcs
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Machines.BitFolds
import Solution.Machines.BinaryFields
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphHeader

/-! Turn a minimum-cut witness into a violated base row. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

private def CutRequest.value (a : CutRequest) (S : Shore a.input.G) : ℚ :=
  Flow.directedCutValue a.net.tail a.net.head a.net.capacity S

private lemma CutRequest.value_edge_sum (a : CutRequest) (S : Shore a.input.G) :
    a.value S = ∑ e ∈ a.input.G.cut univ S, a.input.edgeCapacity e := by
  rw [← directedCutValue_of_edge_caps a.input.G a.input.edgeCapacity S]
  unfold CutRequest.value Flow.directedCutValue
  exact Fintype.sum_equiv a.input.G.bidirectedArc _ _ (fun _ => rfl)

private lemma CutRequest.value_cast (a : CutRequest) (S : Shore a.input.G) :
    (a.value S : ℝ) = (a.input.G.cut a.input.G.free S).card +
      ∑ e ∈ a.input.G.cut a.input.G.links S, realPoint a.input.guide e := by
  classical
  let G := a.input.G
  have hsplit : G.free ∪ G.links = (univ : Edges G) := by ext e; simp [links]
  have hd : Disjoint (G.cut G.free S) (G.cut G.links S) := by
    apply disjoint_left.mpr
    intro e hf hl
    exact (mem_sdiff.mp ((mem_cut_iff G _ _ _).mp hl).1).2 ((mem_cut_iff G _ _ _).mp hf).1
  have hf : (∑ e ∈ G.cut G.free S, a.input.edgeCapacity e) = (G.cut G.free S).card := by
    have h : ∀ e ∈ G.cut G.free S, a.input.edgeCapacity e = 1 := by
      intro e he
      exact ite_eq_left ((mem_cut_iff G _ _ _).mp he).1
    rw [sum_congr rfl h]
    simp
  have hl : (∑ e ∈ G.cut G.links S, a.input.edgeCapacity e) = ∑ e ∈ G.cut G.links S, a.input.guide e :=
    sum_congr rfl fun e h => ite_eq_right (mem_sdiff.mp ((mem_cut_iff G _ _ _).mp h).1).2
  rw [a.value_edge_sum S]
  change ((∑ e ∈ G.cut univ S, a.input.edgeCapacity e : ℚ) : ℝ) = _
  rw [← hsplit,cut_union,sum_union hd,hf,hl,Rat.cast_add,Rat.cast_natCast,Rat.cast_sum]
  rfl

private lemma CutRequest.row_iff (a : CutRequest) (S : Shore a.input.G) :
    a.input.G.rowHolds (realPoint a.input.guide) (.cut S) ↔ 2 ≤ a.value S := by
  classical
  let G := a.input.G
  have hsum : (∑ e ∈ G.links, if e ∈ G.cut G.links S then realPoint a.input.guide e else 0) =
      ∑ e ∈ G.cut G.links S, realPoint a.input.guide e := by
    rw [← sum_filter]
    congr 1
    ext e
    simp [mem_cut_iff]
  change G.rowHolds (realPoint a.input.guide) (.cut S) ↔ _
  simp only [rowHolds,rhs,coeff,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,Int.cast_ite,
    Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,hsum]
  have hcast : (2:ℚ) ≤ a.value S ↔ (2:ℝ) ≤ (a.value S : ℝ) := by exact_mod_cast Iff.rfl
  rw [hcast,a.value_cast S]
  constructor <;> intro h <;> linarith only [h]

private lemma CutRequest.cutFeasible (a : CutRequest)
    (h : ∀ U : Shore a.input.G, U.Nonempty → a.root ∉ U → 2 ≤ a.value U) :
    a.input.G.cutFeasible (realPoint a.input.guide) := by
  classical
  apply (cutFeasible_iff_capacity a.input.G _).mpr
  refine ⟨?_,?_⟩
  · intro e he
    change 0 ≤ (a.input.guide e : ℝ) ∧ (a.input.guide e : ℝ) ≤ 1
    exact_mod_cast a.boxes_ok e he
  · intro S hS
    have hValue : 2 ≤ a.value S := by
      by_cases hr : a.root ∈ S
      · have hn : (univ \ S).Nonempty := by
          by_contra! hz
          apply hS.2
          apply eq_univ_of_forall
          intro v
          by_contra hv
          have hv' : v ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hv⟩
          exact Finset.notMem_empty v (hz ▸ hv')
        have hr' : a.root ∉ univ \ S := fun hv => (mem_sdiff.mp hv).2 hr
        have hc : a.input.G.cut univ (univ \ S) = a.input.G.cut univ S := by
          ext e
          simp only [mem_cut_iff,mem_sdiff,mem_univ,true_and]
          exact (not_congr not_iff_not)
        simpa only [a.value_edge_sum, hc] using h (univ \ S) hn hr'
      · exact h S hS.1 hr
    have hh : (2:ℝ) ≤ (a.value S : ℝ) := by exact_mod_cast hValue
    rwa [a.value_cast S] at hh

private noncomputable def tagCut : Machine :=
  Machine.firstBit.chooseQuery ((Machine.constantWord (true :: natWord 0)).concatOutput Machine.dropBit)
    (Machine.constantWord [false])

noncomputable def cutSearch : Machine :=
  (cutNetwork.machine.compose Machine.rootedCutViolation).compose tagCut

theorem runs_cutSearch (a : CutRequest) (K : ℚ) :
    (a.input.G.cutFeasible (realPoint a.input.guide) ∧ cutSearch.runs a.input.word [false]) ∨
    ∃ reply : a.input.G.Reply, reply.correct a.input.G K (realPoint a.input.guide) a.input.budget ∧
      cutSearch.runs a.input.word (true :: reply.word a.input.G) := by
  have hStart := cutNetwork.runs a
  rcases Machine.runs_rootedCutViolation a.net a.root 2 with ⟨hGood,hRun⟩ | ⟨S,hS,hr,hlt,hRun⟩
  · refine Or.inl ⟨a.cutFeasible hGood,Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hStart hRun) ?_⟩
    exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit false []) (by simp) (fun _ => Machine.runs_constantWord _ _)
  · have hProper : a.input.G.proper S := ⟨hS,fun h => hr (h.symm ▸ mem_univ _)⟩
    have hBad : ¬a.input.G.rowHolds (realPoint a.input.guide) (.cut S) := fun h => (not_lt_of_ge ((a.row_iff S).mp h)) hlt
    refine Or.inr ⟨.base (.cut S),⟨hProper,hBad⟩,Machine.runs_compose _ _ _ _ _
      (Machine.runs_compose _ _ _ _ _ hStart hRun) ?_⟩
    exact Machine.runs_chooseQuery _ _ _ (Machine.runs_firstBit true (setWord S))
      (fun _ => Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord _ _) (Machine.runs_dropBit _ _)) (by simp)

end BoundedWeights.OracleInput
