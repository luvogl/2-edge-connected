module

public import Solution.Ascending.WorkingLeaves
public import Solution.Graph.RestrictedComponents
import Solution.Exchanges.ScanForests
import Solution.Graph.RobustConnectivity
import Mathlib.Tactic

/-! Edges between working blocks form a tree in each old component.
Removing a branching edge uses at least one unit of degree excess. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem split_cut_degrees (W : Finset (Shore G)) (F : Edges G) :
    ∃ R ⊆ F, R.card ≤ (∑ B ∈ W, ((G.cut F B).card - 2)) ∧
      ∀ B ∈ W, (G.cut (F \ R) B).card ≤ 2 := by
  induction F using (measure (Finset.card : Edges G → ℕ)).wf.induction with
  | h F ih =>
    by_cases h : ∃ B ∈ W, 2 < (G.cut F B).card
    · obtain ⟨B,hB,hgt⟩ := h
      obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (G.cut F B).card)
      have heF := (mem_cut_iff G F B e).mp he |>.1
      obtain ⟨R,hR,hr,hBdeg⟩ := ih (F.erase e) (card_erase_lt_of_mem heF)
      have hRne : e ∉ R := fun h => (notMem_erase e F) (hR h)
      have hsum : (∑ C ∈ W, ((G.cut (F.erase e) C).card - 2)) <
          ∑ C ∈ W, ((G.cut F C).card - 2) := by
        apply sum_lt_sum
        · intro C _
          have han := card_le_card (G.cut_mono (erase_subset e F) C)
          omega
        · refine ⟨B,hB,?_⟩
          rw [G.cut_erase]
          have hc := card_erase_add_one he
          omega
      refine ⟨insert e R,insert_subset heF (hR.trans (erase_subset _ _)),?_,?_⟩
      · rw [card_insert_of_notMem hRne]
        omega
      · intro B hB
        have heq : F \ insert e R = F.erase e \ R := by
          ext x
          simp only [mem_sdiff,mem_insert,mem_erase]
          tauto
        exact heq.symm ▸ hBdeg B hB
    · refine ⟨∅,empty_subset _,Nat.zero_le _,fun B hB => ?_⟩
      simpa only [sdiff_empty] using (le_of_not_gt (fun hn => h ⟨B,hB,hn⟩))

theorem relative_bridges_card {A E : Edges G} (hEA : E ⊆ A)
    (hbridge : ∀ e ∈ E, G.bridge A e) {v : Shore G} (hv : v ∈ G.components A) :
    (G.internal E v).card + 1 = ((G.components (A \ E)).filter (· ⊆ v)).card := by
  let F := A \ E
  let P := G.internal F v
  let Q := G.internal E v
  have he : P ∪ Q = G.internal A v := by
    ext e
    simp only [P,Q,F,internal,mem_union,mem_filter,mem_sdiff]
    have hs : e ∈ E → e ∈ A := fun h => hEA h
    tauto
  have hn (e : Fin G.m) (he : e ∈ Q) :
      ¬ G.joined (P ∪ Q.erase e) (G.ends e).1 (G.ends e).2 := by
    have heE : e ∈ E := (mem_filter.mp he).1
    apply mt (joined_mono G ?_) (hbridge e heE).2
    intro f hf
    rcases mem_union.mp hf with h | h
    · obtain ⟨hA,hE⟩ := mem_sdiff.mp (mem_filter.mp h).1
      exact mem_erase.mpr ⟨fun h => hE (h.symm ▸ heE),hA⟩
    · obtain ⟨hne,h⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨hne,hEA (mem_filter.mp h).1⟩
  have hc := G.components_card_add_of_bridges P Q hn
  have hp := G.components_internal_card (sdiff_subset (s := A) (t := E)) hv
  have ha := G.components_internal_card (Subset.rfl : A ⊆ A) hv
  rw [G.subcomponents_self hv,card_singleton] at ha
  have hcount : 1 + (univ \ v).card + Q.card =
      ((G.components (A \ E)).filter (· ⊆ v)).card + (univ \ v).card := calc
    _ = (G.components (G.internal A v)).card + Q.card := congrArg (· + Q.card) ha.symm
    _ = (G.components P).card := by rw [← he]; exact hc
    _ = _ := hp
  change Q.card + 1 = ((G.components (A \ E)).filter (· ⊆ v)).card
  omega

namespace Climb

variable {G : Graph} (a : Climb G)

@[expose] def workingLabels (i : ℕ) (A : Edges G) (v : Shore G) : Edges G :=
  G.internal (G.exposedBridges a.x A (a.reserve i A)) v

theorem workingLabels_cut {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v B : Shore G} (hv : v ∈ a.parts i) (hB : B ∈ a.blocks i A v) :
    G.cut (a.workingLabels i A v) B = G.cut A B := by
  let E := G.exposedBridges a.x A (a.reserve i A)
  have hBv := (mem_filter.mp hB).2
  have hvA := hA.2.2.symm ▸ hv
  have hcut : G.cut (A \ E) B = ∅ := by
    obtain ⟨u,rfl⟩ := (mem_components_iff G _ _).mp (mem_filter.mp hB).1
    exact G.cut_component _ _
  have hs : a.workingLabels i A v ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  apply Subset.antisymm (G.cut_mono hs B)
  intro e he
  obtain ⟨heA,hcross⟩ := (mem_cut_iff G _ _ _).mp he
  have heE : e ∈ E := by
    by_contra hn
    exact hcross ((cut_eq_empty_iff G _ _).mp hcut _ (mem_sdiff.mpr ⟨heA,hn⟩))
  have hs := G.componentEnds hvA heA
  have hend : (G.ends e).1 ∈ v ∧ (G.ends e).2 ∈ v := by
    by_cases hl : (G.ends e).1 ∈ B
    · exact ⟨hBv hl,hs.mp (hBv hl)⟩
    · have hr : (G.ends e).2 ∈ B := by by_contra hn; exact hcross (iff_of_false hl hn)
      exact ⟨hs.mpr (hBv hr),hBv hr⟩
  exact (mem_cut_iff G _ _ _).mpr ⟨mem_filter.mpr ⟨heE,hend⟩,hcross⟩

theorem workingLabels_card {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) :
    (a.workingLabels i A v).card + 1 = (a.blocks i A v).card :=
  G.relative_bridges_card (filter_subset _ _) (fun _ he => (mem_filter.mp he).2.1) (hA.2.2.symm ▸ hv)

theorem workingLabels_degree_sum {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) :
    (∑ B ∈ a.blocks i A v, (G.cut A B).card) = 2 * (a.workingLabels i A v).card := by
  let E := G.exposedBridges a.x A (a.reserve i A)
  let F := A \ E
  let Q := a.workingLabels i A v
  let W := a.blocks i A v
  have hW : W ⊆ G.components F := filter_subset _ _
  have h := G.sum_component_cuts F Q W hW (fun _ => 1)
  have hcross : G.crossingLabels F ∩ Q = Q := by
    apply inter_eq_right.mpr
    intro e he
    have heE : e ∈ E := (mem_filter.mp he).1
    have hn := (mem_filter.mp heE).2.1.2
    apply (G.mem_crossingLabels F e).mpr
    apply mt (joined_mono G ?_) hn
    intro f hf
    obtain ⟨hfA,hfE⟩ := mem_sdiff.mp hf
    exact mem_erase.mpr ⟨fun hh => hfE (hh.symm ▸ heE),hfA⟩
  have hInt : G.internal Q v = Q := filter_eq_self.mpr fun e he => (mem_filter.mp he).2
  have hCut : G.cut Q v = ∅ := (cut_eq_empty_iff G _ _).mpr
    fun e he => iff_of_true (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
  rw [a.blocks_cover hA hv,hcross,hInt,hCut] at h
  simp only [mass,sum_const,nsmul_eq_mul,mul_one] at h
  have hh : (∑ B ∈ W, (G.cut Q B).card) = 2 * Q.card := by exact_mod_cast h
  rw [← hh]
  exact sum_congr rfl fun B hB => congrArg Finset.card (a.workingLabels_cut hA hv hB).symm

theorem working_block_degree_pos {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v B : Shore G} (hv : v ∈ a.parts i) (hB : B ∈ a.blocks i A v)
    (hW : 1 < (a.blocks i A v).card) : 0 < (G.cut A B).card := by
  have hBn := G.components_nonempty _ (mem_filter.mp hB).1
  obtain ⟨u,hu⟩ := hBn
  have hne : ((a.blocks i A v).erase B).Nonempty := card_pos.mp (by
    have := card_erase_add_one hB
    omega)
  obtain ⟨C,hC⟩ := hne
  obtain ⟨w,hw⟩ := G.components_nonempty _ (mem_filter.mp (mem_erase.mp hC).2).1
  have hnot : w ∉ B := fun h => disjoint_left.mp (G.components_disjoint _
    C (mem_filter.mp (mem_erase.mp hC).2).1 B (mem_filter.mp hB).1 (mem_erase.mp hC).1) hw h
  have hvA : v ∈ G.components A := hA.2.2.symm ▸ hv
  have hjoins := G.joined_componentEdges_of_mem hvA ((mem_filter.mp hB).2 hu)
    ((mem_filter.mp (mem_erase.mp hC).2).2 hw)
  have hj := joined_mono G (fun e he => (G.mem_componentEdges.mp he).1) hjoins
  apply card_pos.mpr
  by_contra! h
  exact hnot ((joined_iff G _ _ _).mp hj _ h |>.mp hu)

theorem working_degree_balance {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) (h : 1 < (a.blocks i A v).card) :
    (a.leaves i A v).card = 2 + ∑ B ∈ a.blocks i A v, ((G.cut A B).card - 2) := by
  let W := a.blocks i A v
  let d (B : Shore G) := (G.cut A B).card
  have hn := a.workingLabels_card hA hv
  have hd := a.workingLabels_degree_sum hA hv
  change (∑ B ∈ W, d B) = _ at hd
  change _ + 1 = W.card at hn
  change _ = 2 + ∑ B ∈ W, (d B - 2)
  have he : (∑ B ∈ W, d B) + (a.leaves i A v).card =
      2 * W.card + ∑ B ∈ W, (d B - 2) := by
    have hL : (a.leaves i A v).card = ∑ B ∈ W, if d B = 1 then 1 else 0 := by
      rw [← sum_filter]
      change (W.filter (fun B => d B = 1)).card = _
      simp
    rw [hL,← sum_add_distrib,show 2 * W.card = ∑ _ ∈ W, 2 by simp [mul_comm],← sum_add_distrib]
    exact sum_congr rfl fun B hB => by
      have hp : 1 ≤ d B := a.working_block_degree_pos hA hv hB h
      split <;> omega
  omega

theorem working_excess {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) :
    (∑ B ∈ a.blocks i A v, ((G.cut A B).card - 2)) = (a.leaves i A v).card - 2 := by
  let W := a.blocks i A v
  let d (B : Shore G) := (G.cut A B).card
  let Q := a.workingLabels i A v
  have hn := a.workingLabels_card hA hv
  have hd := a.workingLabels_degree_sum hA hv
  change (∑ B ∈ W, d B) = 2 * Q.card at hd
  change Q.card + 1 = W.card at hn
  by_cases h : 1 < W.card
  · have he := a.working_degree_balance hA hv h
    omega
  · have hzero : (∑ B ∈ W, d B) = 0 := by omega
    have hd0 (B : Shore G) (hB : B ∈ W) : d B = 0 := by
      have hb := single_le_sum (f := d) (fun B _ => Nat.zero_le _) hB
      omega
    have hl : a.leaves i A v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      have h := hd0 B (mem_filter.mp hB).1
      have hh : d B = 1 := (mem_filter.mp hB).2
      omega
    simp only [hl,card_empty,Nat.zero_sub]
    apply sum_eq_zero
    intro B hB
    change d B - 2 = 0
    rw [hd0 B hB]

theorem split_working_labels {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) :
    ∃ R ⊆ a.workingLabels i A v, R.card ≤ (a.leaves i A v).card - 2 ∧ a.onPaths i A v R := by
  obtain ⟨R,hR,hcard,h⟩ := G.split_cut_degrees (a.blocks i A v) (a.workingLabels i A v)
  have he : (∑ B ∈ a.blocks i A v, ((G.cut (a.workingLabels i A v) B).card - 2)) =
      (a.leaves i A v).card - 2 := by
    rw [← a.working_excess hA hv]
    exact sum_congr rfl fun B hB => by rw [a.workingLabels_cut hA hv hB]
  rw [he] at hcard
  refine ⟨R,hR,hcard,fun B hB => ?_⟩
  have he : G.cut (A \ R) B = G.cut (a.workingLabels i A v \ R) B := by
    have hs (P : Edges G) : G.cut (P \ R) B = G.cut P B \ R := by
      ext e
      simp only [mem_sdiff,mem_cut_iff]
      tauto
    rw [hs A,hs _,a.workingLabels_cut hA hv hB]
  rw [he]
  exact h B hB

end Climb
end Graph
end WeightedECSS
