module

public import Solution.Ascending.Eligibility
public import Solution.Graph.ComponentRefinement
import Solution.Graph.RobustConnectivity
import Solution.Parameters
import Solution.Relaxation.IntegralPoints
import Mathlib.Tactic

/-! A leaf block of the working forest determines an exposed bridge.
Its cut in the reserve agrees with the bridge's fundamental reserve cut. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

namespace Climb

variable {G : Graph} (a : Climb G)

theorem reserve_subset_processed (ha : a.valid) (i : ℕ) (A : Edges G) :
    a.reserve i A ⊆ (univ \ a.rest i) := by
  intro e he
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
  obtain ⟨S,hS,he⟩ := mem_biUnion.mp he
  have hb := (mem_filter.mp he).1
  rw [a.band_eq_rest_diff] at hb
  have hanti : Antitone a.rest := antitone_nat_of_succ_le (a.rest_succ_subset ha)
  exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (mem_sdiff.mp hb).2 (hanti (Nat.succ_le_iff.mpr (mem_range.mp hj)) h)⟩

theorem leaf_exposed {i : ℕ} {A : Edges G} {v B : Shore G} (hB : B ∈ a.leaves i A v) :
    G.exposed a.x A (a.reserve i A) B := by
  obtain ⟨hb,hcard⟩ := mem_filter.mp hB
  have hwork := (mem_filter.mp hb).1
  obtain ⟨f,hf⟩ := card_eq_one.mp hcard
  refine ⟨f,?_,hf⟩
  have hfCut : f ∈ G.cut A B := hf ▸ mem_singleton_self f
  have hfA := (mem_cut_iff G _ _ _).mp hfCut
  have hnone : G.cut (A \ G.exposedBridges a.x A (a.reserve i A)) B = ∅ := by
    obtain ⟨u,rfl⟩ := (mem_components_iff G _ _).mp hwork
    exact G.cut_component _ _
  by_contra hn
  have hh := (mem_cut_iff G (A \ G.exposedBridges a.x A (a.reserve i A)) B f).mpr
    ⟨mem_sdiff.mpr ⟨hfA.1,hn⟩,hfA.2⟩
  simp only [hnone,notMem_empty] at hh

theorem reserve_cut_leaf_small (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v B : Shore G} (hv : v ∈ a.parts i) (hB : B ∈ a.leaves i A v) :
    G.mass a.x (G.cut (a.reserve i A) B) < (rho : ℝ) := by
  let R := a.reserve i A
  obtain ⟨f,hf,hfcut⟩ := a.leaf_exposed hB
  have hsmall := (mem_filter.mp hf).2.2
  obtain ⟨hfA,hfcross⟩ := (mem_cut_iff G A B f).mp (hfcut ▸ mem_singleton_self f)
  have hBv := (mem_filter.mp (mem_filter.mp hB).1).2
  have hvA : v ∈ G.components A := hA.2.2.symm ▸ hv
  obtain ⟨u,hu⟩ := (mem_components_iff G _ _).mp hvA
  have hwithin (p q : V G) (hp : p ∈ v) (hq : q ∈ v) : G.joined A p q :=
    joined_trans G (joined_symm G ((mem_component_iff G _ _ _).mp (hu.symm ▸ hp)))
      ((mem_component_iff G _ _ _).mp (hu.symm ▸ hq))
  have hleft : (G.ends f).1 ∈ v := by
    by_cases h : (G.ends f).1 ∈ B
    · exact hBv h
    · have hR : (G.ends f).2 ∈ B := by
        by_contra hn
        exact hfcross (iff_of_false h hn)
      have hr := (mem_component_iff G _ _ _).mp (hu.symm ▸ hBv hR)
      exact hu ▸ (mem_component_iff G _ _ _).mpr
        (joined_trans G hr (joined_symm G (joined_of_mem G hfA)))
  let S := G.component (A.erase f) (G.ends f).1
  have hSv : S ⊆ v := G.component_subset_of_mem (erase_subset _ _) hvA hleft
  have hrest := a.reserve_subset_processed ha i A
  have hcutv : G.cut R v = ∅ := by
    have hc : G.cut (univ \ a.rest i) v = ∅ := by
      obtain ⟨s,rfl⟩ := (mem_components_iff G _ _).mp hv
      exact G.cut_component _ _
    exact subset_empty.mp ((G.cut_mono hrest v).trans_eq hc)
  have hmem (p : V G) (hp : p ∈ v) :
      p ∈ S ↔ ((G.ends f).1 ∈ B ↔ p ∈ B) :=
    (mem_component_iff G _ _ _).trans
      (joined_erase_iff_of_singleton_cut G hfcut (hwithin _ _ hleft hp))
  have he : G.cut R S = G.cut R B := by
    by_cases hfB : (G.ends f).1 ∈ B
    · have heq : S = B := by
        ext p
        refine ⟨fun hp => ((hmem p (hSv hp)).mp hp).mp hfB,fun hp => ?_⟩
        exact (hmem p (hBv hp)).mpr (iff_of_true hfB hp)
      rw [heq]
    · have heq : S = v \ B := by
        ext p
        refine ⟨fun hp => mem_sdiff.mpr ⟨hSv hp,fun h => hfB (((hmem p (hSv hp)).mp hp).mpr h)⟩,
          fun hp => ?_⟩
        exact (hmem p (mem_sdiff.mp hp).1).mpr (iff_of_false hfB (mem_sdiff.mp hp).2)
      rw [heq]
      ext e
      simp only [mem_cut_iff,mem_sdiff]
      apply and_congr_right
      intro he
      apply not_congr
      have h₁ := (cut_eq_empty_iff G R v).mp hcutv e he
      by_cases hl : (G.ends e).1 ∈ v
      · simp only [hl,h₁.mp hl,true_and,not_iff_not]
      · have hr : (G.ends e).2 ∉ v := fun h => hl (h₁.mpr h)
        have hlB : (G.ends e).1 ∉ B := fun h => hl (hBv h)
        have hrB : (G.ends e).2 ∉ B := fun h => hr (hBv h)
        simp only [hl,hr,hlB,hrB,false_and]
  rw [← he]
  exact hsmall

theorem leaf_crosses_internal {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v B : Shore G} (hv : v ∈ a.parts i) (hB : B ∈ a.leaves i A v) :
    (G.cut (G.internal A v) B).Nonempty := by
  have hBv := (mem_filter.mp (mem_filter.mp hB).1).2
  have hex := a.leaf_exposed hB
  obtain ⟨f,_,hfc⟩ := hex
  have he := (mem_cut_iff G _ _ _).mp (hfc ▸ mem_singleton_self f)
  have hcut : G.cut A v = ∅ := by
    obtain ⟨u,rfl⟩ := (mem_components_iff G _ _).mp (hA.2.2.symm ▸ hv)
    exact G.cut_component _ _
  have ht := (cut_eq_empty_iff G _ _).mp hcut f he.1
  have hb : (G.ends f).1 ∈ v ∧ (G.ends f).2 ∈ v := by
    by_cases hl : (G.ends f).1 ∈ B
    · exact ⟨hBv hl,ht.mp (hBv hl)⟩
    · have hr : (G.ends f).2 ∈ B := by by_contra hn; exact he.2 (iff_of_false hl hn)
      exact ⟨ht.mpr (hBv hr),hBv hr⟩
  exact ⟨f,(mem_cut_iff G _ _ _).mpr ⟨mem_filter.mpr ⟨he.1,hb⟩,he.2⟩⟩

theorem leaf_unprocessed_of_bound (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {j : ℕ} {flags : Finset (Shore G)}
    {origin : Shore G → Penalty G → Prop}
    (hinv : a.invariant i A j flags origin) {v B : Shore G} (hv : v ∈ a.parts i)
    (hB : B ∈ a.leaves i A v) {b : ℝ} (hb : penaltyBound j (v ∈ flags) ≤ b) :
    1 - b ≤ G.mass a.x (G.cut (a.rest i) B) := by
  let R := a.reserve i A
  have hex := a.leaf_exposed hB
  have hcross := a.leaf_crosses_internal hA hv hB
  obtain ⟨P,_,hcert⟩ := hinv v hv B hex hcross
  have hpc := hcert.2.1
  have hholds := hcert.2.2.1
  change 1 ≤ G.mass a.x (G.cut (R ∪ a.rest i) B) + G.evalPenalty P a.x at hholds
  have hdis : Disjoint (G.cut R B) (G.cut (a.rest i) B) := by
    apply disjoint_left.mpr
    intro e he hf
    exact (mem_sdiff.mp (a.reserve_subset_processed ha i A ((mem_filter.mp he).1))).2
      ((mem_filter.mp hf).1)
  simp only [G.cut_union,mass,sum_union hdis] at hholds
  have hsmall := a.reserve_cut_leaf_small ha hA hv hB
  change 1 ≤ G.mass a.x (G.cut (a.reserve i A) B) + G.mass a.x (G.cut (a.rest i) B) +
    G.evalPenalty P a.x at hholds
  linarith only [hpc,hholds,hsmall,hb]

theorem leaf_unprocessed_bound (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {j : ℕ} (hj : j ≤ periodB) {flags : Finset (Shore G)}
    (hinv : a.invariant i A j flags) {v B : Shore G} (hv : v ∈ a.parts i)
    (hB : B ∈ a.leaves i A v) :
    1 - penaltyBound periodB True ≤ G.mass a.x (G.cut (a.rest i) B) := by
  exact a.leaf_unprocessed_of_bound ha hA hinv hv hB (penalty_le_maximal hj _)

theorem blocks_cover {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) : (a.blocks i A v).biUnion id = v :=
  G.subcomponents_cover (sdiff_subset (s := A)) (hA.2.2.symm ▸ hv)

theorem blocks_total_incidence (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) :
    (∑ B ∈ a.blocks i A v, G.mass a.x (G.cut (a.rest i) B)) ≤ 2 + 2 * a.account i v := by
  let F := A \ G.exposedBridges a.x A (a.reserve i A)
  let W := a.blocks i A v
  have hx (e : E G) : 0 ≤ a.x e := (ha.1.2.2.2.1.1.1 e).1
  have hW : W ⊆ G.components F := filter_subset _ _
  have hcut := G.sum_component_cuts F (a.rest i) W hW a.x
  rw [a.blocks_cover hA hv] at hcut
  have hbound : G.mass a.x (G.cut (a.rest i) v) ≤ 2 * G.halfSlack a.x v + 2 := by
    by_cases h : v = univ
    · simp [h,mass,cut,halfSlack]
    · rw [← G.mass_cut_eq_halfSlack a.x h]
      exact sum_le_sum_of_subset_of_nonneg (G.cut_mono (subset_univ _) _) (fun e _ _ => hx e)
  have hm : G.mass a.x (G.internal (G.crossingLabels F ∩ a.rest i) v) ≤ a.insideMass i v :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ inter_subset_right) (fun e _ _ => hx e)
  change _ ≤ 2 + 2 * a.account i v
  unfold account
  linarith only [hcut,hbound,hm]

theorem leaf_total_incidence (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {v : Shore G} (hv : v ∈ a.parts i) :
    (∑ B ∈ a.leaves i A v, G.mass a.x (G.cut (a.rest i) B)) ≤ 2 + 2 * a.account i v := by
  have hx (e : E G) : 0 ≤ a.x e := (ha.1.2.2.2.1.1.1 e).1
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun B _ _ => G.mass_nonneg hx (G.cut (a.rest i) B))).trans
    (a.blocks_total_incidence ha hA hv)

theorem leaves_incidence_le (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {j : ℕ} (hj : j ≤ periodB) {flags : Finset (Shore G)}
    (hinv : a.invariant i A j flags) {v : Shore G} (hv : v ∈ a.parts i) :
    (1 - penaltyBound periodB True) * ((a.leaves i A v).card : ℝ) ≤ 2 + 2 * a.account i v := by
  calc
    _ = ∑ _ ∈ a.leaves i A v, (1 - penaltyBound periodB True) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun B hB => a.leaf_unprocessed_bound ha hA hj hinv hv hB
    _ ≤ _ := a.leaf_total_incidence ha hA hv

theorem leaves_charge (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {j : ℕ} (hj : j ≤ periodB) {flags : Finset (Shore G)}
    (hinv : a.invariant i A j flags) {v : Shore G} (hv : v ∈ a.parts i)
    (hl : 3 ≤ (a.leaves i A v).card) :
    (((a.leaves i A v).card : ℝ) - 2)/2 ≤
      (1 - penaltyBound periodB True) * (a.leaves i A v).card - 2 ∧
      (1 - penaltyBound periodB True) * (a.leaves i A v).card - 2 ≤ 2 * a.account i v := by
  have hb := maximal_penalty_small
  have hl' : (3 : ℝ) ≤ (a.leaves i A v).card := by exact_mod_cast hl
  have hh := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ (a.leaves i A v).card by positivity)
  have hn := a.leaves_incidence_le ha hA hj hinv hv
  exact ⟨by linarith only [hl',hh],by linarith only [hn]⟩

theorem eligible_leaf_count (ha : a.valid) {i : ℕ} {A : Edges G} (hA : a.prefixOK i A)
    {j : ℕ} (hj : j ≤ periodB) {flags : Finset (Shore G)}
    (hinv : a.invariant i A j flags) {v : Shore G} (hv : v ∈ a.parts i)
    (he : a.eligibleChild i v) : (a.leaves i A v).card ≤ 2 := by
  have hx (e : E G) : 0 ≤ a.x e := (ha.1.2.2.2.1.1.1 e).1
  have hb := maximal_penalty_small
  have hr : (rho : ℝ) ≤ 1 / 100 := by
    have h := (Rat.cast_le (K := ℝ)).mpr
      (rho_le_small.trans (by norm_num : (1 / (10^50 : ℚ)) ≤ 1 / 100))
    push_cast at h
    exact h
  have hi : 2 * a.insideMass i v ≤ 1/20 :=
    (le_add_of_nonneg_right (G.mass_nonneg hx _)).trans he.2
  have hinc := a.leaves_incidence_le ha hA hj hinv hv
  have hd : 0 ≤ 1 - penaltyBound periodB True := by linarith
  by_contra! h
  have h₃ : (3 : ℝ) ≤ (a.leaves i A v).card := by exact_mod_cast h
  have hh := (mul_le_mul_of_nonneg_left h₃ hd).trans hinc
  unfold account at hh
  linarith only [hh,hb,hr,hi,he.1]

end Climb
end Graph
end WeightedECSS
