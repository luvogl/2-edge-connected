module

public import Solution.Assembly.ComparisonQuotient
public import Solution.Assembly.StateVerifier
import all Solution.Frontier.StopStates
import Mathlib.Tactic

/-! A bounded candidate prescribes every child's exit mask. Reuse the
cheapest matching child states and buy its labels once. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

structure CycleTrial where
  a : FrontierInput
  B : Edges a.G

namespace CycleTrial
variable (x : CycleTrial)

abbrev G := x.a.G
@[expose] def members : Finset (Shore x.G) := x.G.children x.a.d x.a.C

@[expose] def needs (F : Shore x.G) : Edges x.G := x.G.cut (x.B ∪ x.a.X) F

@[expose] def table : List (State x.G) := x.a.table.filter fun t => decide (t.exits = x.needs t.cluster)

@[reducible, expose] def refilter : FrontierInput :=
  { x.a with
    table := x.table
    stateTable := fun t ht => x.a.stateTable t (List.mem_filter.mp ht).1 }

@[expose] def purchase : Edges x.G :=
  x.B ∪ x.members.biUnion x.refilter.toStopData.bought

lemma partition : Partition x.a.C x.members := x.G.children_partition x.a.d x.a.stateIndex.1 (by
  have := x.a.stateIndex.2.1
  omega)

lemma member_cluster {F : Shore x.G} (hF : F ∈ x.members) : F ∈ x.G.clusters x.a.d := (mem_filter.mp hF).1

lemma member_proper {F : Shore x.G} (hF : F ∈ x.members) : F ⊂ x.a.C := (mem_filter.mp hF).2.1

lemma matching_exits {F : Shore x.G} {i : Fin x.table.length} (h : x.refilter.toStopData.best F = some i) :
    (x.table.get i).exits = x.needs F := by
  have hCl : (x.table.get i).cluster = F := (x.refilter.toStopData.best_spec h).1.1
  have hm := (List.mem_filter.mp (List.get_mem x.table i)).2
  have he : (x.table.get i).exits = x.needs (x.table.get i).cluster := of_decide_eq_true hm
  rwa [hCl] at he

lemma internal_needs {F : Shore x.G} (hF : F ∈ x.members) : x.G.internal (x.needs F) x.a.C ⊆ x.B := by
  intro e he
  obtain ⟨he,h1,h2⟩ := mem_filter.mp he
  have h := (x.G.mem_cut_iff _ _ _).mp he
  refine (mem_union.mp h.1).resolve_right (fun hX => ?_)
  exact ((x.G.mem_cut_iff _ _ _).mp (x.a.exits_cut hX)).2 (iff_of_true h1 h2)

lemma internal_matching {F : Shore x.G} (hF : F ∈ x.members) :
    x.G.internal (x.refilter.toStopData.exits F) x.a.C ⊆ x.B := by
  by_cases hn : F.card = 1
  · simp [StopData.exits,StopData.state,hn,internal]
  · cases h : x.refilter.toStopData.best F with
    | none => simp [StopData.exits,StopData.state,hn,h,internal]
    | some i =>
      have he := x.matching_exits h
      rw [StopData.exits,StopData.state,ite_eq_right hn,h]
      change x.G.internal (x.table.get i).exits x.a.C ⊆ x.B
      exact he.symm ▸ x.internal_needs hF

lemma combine_eq (hFront : x.G.frontier x.a.d x.a.C x.a.X x.table x.members) :
    (x.refilter.toStopData.stored x.refilter.stateTable hFront).combine x.B = x.purchase := by
  change x.B ∪ x.members.biUnion (fun F => x.refilter.toStopData.bought F ∪
    x.G.internal (x.refilter.toStopData.exits F) x.a.C) = x.purchase
  ext e
  refine ⟨?_,?_⟩
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · exact mem_union_left _ hm
    · obtain ⟨F,hF,h⟩ := mem_biUnion.mp hm
      exact (mem_union.mp h).elim
        (fun h => mem_union_right _ (mem_biUnion.mpr ⟨F,hF,h⟩))
        (fun h => mem_union_left _ (x.internal_matching hF h))
  · intro hm
    rcases mem_union.mp hm with hm | hm
    · exact mem_union_left _ hm
    · obtain ⟨F,hF,h⟩ := mem_biUnion.mp hm
      exact mem_union_right _ (mem_biUnion.mpr ⟨F,hF,mem_union_left _ h⟩)

lemma comparison_needs {O : Edges x.G} (hX : x.a.X = x.G.cut O x.a.C)
    (hB : x.B = O ∩ x.G.interCluster x.a.C x.members)
    {F : Shore x.G} (hF : F ∈ x.members) :
    x.needs F = x.G.cut O F := by
  rw [needs,hB,hX,cut_split (O := O) (x.partition.inside hF)]
  ext e
  have hI : e ∈ x.G.cut (x.G.internal O x.a.C) F ↔ e ∈ x.G.cut (O ∩ x.G.interCluster x.a.C x.members) F := by
    refine ⟨?_,?_⟩
    · intro he
      obtain ⟨h0,h1⟩ := (x.G.mem_cut_iff _ _ _).mp he
      have h := (mem_filter.mp h0)
      have hX' : e ∈ x.G.cut univ F := (x.G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,h1⟩
      have hI' : e ∈ x.G.interCluster x.a.C x.members :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.2⟩,F,hF,hX'⟩
      exact (x.G.mem_cut_iff _ _ _).mpr ⟨mem_inter.mpr ⟨h.1,hI'⟩,h1⟩
    · intro he
      obtain ⟨h0,h1⟩ := (x.G.mem_cut_iff _ _ _).mp he
      have h := mem_inter.mp h0
      exact (x.G.mem_cut_iff _ _ _).mpr
        ⟨mem_filter.mpr ⟨h.1,(mem_filter.mp (mem_filter.mp h.2).1).2⟩,h1⟩
  simp only [mem_union,x.G.mem_cut_iff,mem_inter]
  rw [x.G.mem_cut_iff,x.G.mem_cut_iff] at hI
  simp only [mem_inter] at hI
  tauto

lemma comparison_frontier {O : Edges x.G} (hO : x.G.feasible O) (hX : x.a.X = x.G.cut O x.a.C)
    (hB : x.B = O ∩ x.G.interCluster x.a.C x.members)
    (hGood : goodCluster x.G (realPoint x.a.g) O x.a.C)
    (hChild : ∀ F ∈ x.members, goodCluster x.G (realPoint x.a.g) O F)
    (hStates : ∀ F ∈ x.members, 1 < F.card → ∃ t ∈ x.a.table, t.cluster = F ∧ t.exits = x.G.cut O F) :
    x.G.frontier x.a.d x.a.C x.a.X x.table x.members := by
  refine ⟨x.partition.covers,x.partition.disjoint,fun F hF => ⟨x.member_proper hF,x.member_cluster hF,?_⟩⟩
  by_cases h : F.card = 1
  · exact Or.inl h
  · have hNon := (x.partition.nonempty F hF).card_pos
    obtain ⟨t,ht,hCl,hE⟩ := hStates F hF (by omega)
    have hMatch : t ∈ x.table := List.mem_filter.mpr ⟨ht,decide_eq_true (by rw [hCl,x.comparison_needs hX hB hF,hE])⟩
    refine Or.inr ⟨t,hMatch,?_⟩
    rw [hX]
    exact comparison_can_stop hO hGood (x.member_proper hF) (x.member_cluster hF) (hChild F hF) hCl hE

lemma comparison_purchase {O : Edges x.G} (hO : x.G.feasible O) (hX : x.a.X = x.G.cut O x.a.C)
    (hB : x.B = O ∩ x.G.interCluster x.a.C x.members)
    (hGood : goodCluster x.G (realPoint x.a.g) O x.a.C)
    (hChild : ∀ F ∈ x.members, goodCluster x.G (realPoint x.a.g) O F)
    (hStates : ∀ F ∈ x.members, 1 < F.card → ∃ t ∈ x.a.table, t.cluster = F ∧ t.exits = x.G.cut O F) :
    x.G.statePurchase x.a.C x.a.X x.purchase := by
  have hF := x.comparison_frontier hO hX hB hGood hChild hStates
  have hJ : x.G.joinsFrontier x.a.C x.a.X x.members x.B := by
    rw [hB]
    apply FrontierInputQuotient.joins x.a x.members O x.partition
      (x.G.children_card_ge_two x.a.d x.a.stateIndex.1 (by have := x.a.stateIndex.2.1; omega)) hO hX
    intro F hF _
    exact ((hChild F hF).resolve_left (fun he => (x.member_proper hF).not_ge (he ▸ subset_univ _))).1
  rw [← x.combine_eq hF]
  exact assemble_state x.partition hJ (x.refilter.toStopData.stored x.refilter.stateTable hF) x.a.exits_cut
    (by by_cases h : x.a.X = ∅; exact Or.inl h; exact Or.inr (x.a.exits_two h))

lemma purchase_cost_le (bound : Shore x.G → ℚ)
    (hN : ∀ F ∈ x.members, 0 ≤ bound F)
    (hChoose : ∀ F ∈ x.members, 1 < F.card →
      ∃ t ∈ x.table, x.G.canStop x.a.C x.a.X F t ∧ x.G.cost x.a.d t.bought ≤ bound F) :
    x.G.cost x.a.d x.purchase ≤ x.G.cost x.a.d x.B + ∑ F ∈ x.members,bound F := by
  have hStopBound (F : Shore x.G) (hF : F ∈ x.members) :
      x.G.cost x.a.d (x.refilter.toStopData.bought F) ≤ bound F := by
    by_cases h : F.card = 1
    · simpa [StopData.bought,StopData.state,h,cost] using hN F hF
    · have hCard := (x.partition.nonempty F hF).card_pos
      obtain ⟨t,ht,hStop,hCost⟩ := hChoose F hF (by omega)
      obtain ⟨i,hi⟩ := x.refilter.toStopData.best_of_available ⟨t,ht,hStop⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp ht
      have hComp := (x.refilter.toStopData.best_spec hi).2 j
        (show x.G.canStop x.a.C x.a.X F (x.table.get j) from hj.symm ▸ hStop)
      have hEi := x.matching_exits hi
      have hE : t.exits = x.needs F := by
        have hm := (List.mem_filter.mp ht).2
        have he : t.exits = x.needs t.cluster := of_decide_eq_true hm
        rwa [hStop.1] at he
      have hScore : x.G.cost x.a.d (x.table.get i).bought ≤ x.G.cost x.a.d t.bought := by
        change x.G.cost x.a.d (x.table.get i).bought + x.G.cost x.a.d (x.G.internal (x.table.get i).exits x.a.C) ≤
          x.G.cost x.a.d (x.table.get j).bought + x.G.cost x.a.d (x.G.internal (x.table.get j).exits x.a.C) at hComp
        rw [hj,hE,hEi] at hComp
        exact (add_le_add_iff_right _).mp hComp
      rw [StopData.bought,StopData.state,ite_eq_right h,hi]
      exact hScore.trans hCost
  have hSum := sum_le_sum (s := x.members) hStopBound
  have hUnion := cost_union_le x.G x.a.d x.a.hD x.B (x.members.biUnion x.refilter.toStopData.bought)
  have hRows := cost_biUnion_le x.G x.a.d x.a.hD x.members x.refilter.toStopData.bought
  exact hUnion.trans (add_le_add (le_refl _) (hRows.trans hSum))

end CycleTrial
end WeightedECSS.Assembly
