module

public import Solution.Ascending.ResetHistory
import Mathlib.Tactic

/-! Tracking a source component through its ancestors gives the stopping
merger for any saving flag absent at the final level. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem flag_first_receiver {t : Trace G} {i j : ℕ} (ha : a.valid) (h : a.history t i)
    (hji : j < i) {C : Shore G} (hC : C ∈ a.parts (j+1)) (hCsave : C ∈ t.saving j)
    (hflag : ¬ ∃ A ∈ t.flags i, C ⊆ A) : ∃ k < i, ∃ D, a.firstReceiver j C k D := by
  obtain ⟨u,hu⟩ := G.components_nonempty _ hC
  let parent (k : ℕ) := G.component (univ \ a.rest k) u
  have hpart (k : ℕ) : parent k ∈ a.parts k := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
  have hself (k : ℕ) : u ∈ parent k := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hbase : parent (j+1) = C := by
    by_contra hn
    exact disjoint_left.mp (G.components_disjoint _ (parent (j+1)) (hpart _) C hC hn) (hself _) hu
  have hnest (k : ℕ) : parent k ⊆ parent (k+1) :=
    G.component_subset_of_mem (sdiff_subset_sdiff_right univ (a.rest_succ_subset ha k)) (hpart _) (hself _)
  have hCsub (k : ℕ) (hk : j+1 ≤ k) : C ⊆ parent k := by
    rw [← hbase]
    exact monotone_nat_of_le_succ (f := parent) hnest hk
  have hex : ∃ k, j < k ∧ k < i ∧ ∃ D, a.receives C k D := by
    by_contra! hno
    have hprop (k : ℕ) (hj : j+1 ≤ k) (hk : k ≤ i) : parent k ∈ t.flags k := by
      induction k, hj using Nat.le_induction with
      | base =>
        have hs := (h.2.2.2 j hji).2.2.2.2
        rw [hbase,hs.2.2.2.1]
        exact mem_filter.mpr ⟨hC,Or.inl hCsave⟩
      | succ k hj ih =>
        have hki : k < i := by omega
        have hs := (h.2.2.2 k hki).2.2.2.2
        have hv : parent k ∈ a.kids k (parent (k+1)) := mem_filter.mpr ⟨hpart k,hnest k⟩
        have hNo : ¬ a.large k (parent (k+1)) ∨ ¬ a.eligibleChild k (parent k) := by
          by_contra! hbad
          exact hno k (by omega) hki _ ⟨hbad.1,parent k,hv,hCsub k hj,hbad.2⟩
        rw [hs.2.2.2.1]
        exact mem_filter.mpr ⟨hpart (k+1),Or.inr ⟨parent k,hv,ih hki.le,hNo⟩⟩
    exact hflag ⟨parent i,hprop i (Nat.succ_le_iff.mpr hji) le_rfl,hCsub i (Nat.succ_le_iff.mpr hji)⟩
  obtain ⟨hjk,hki,D,hD⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,hki,D,hjk,hD,fun k hJ hK E hE => ?_⟩
  exact (not_lt_of_ge (Nat.find_min' hex ⟨hJ,hK.trans hki,E,hE⟩)) hK

end WeightedECSS.Graph.Climb
