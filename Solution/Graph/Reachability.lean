module

public import Model
public import Solution.Machines.ComponentMasks
public import Solution.Machines.Reachability
import Solution.Graph.Connectivity

/-! Connect Boolean matrix reachability to the cut definition of components. -/

public section
noncomputable section
open Finset Function
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def touching (A : Edges G) (v w : V G) : Prop :=
  v = w ∨ ∃ e ∈ A, G.ends e = (v,w) ∨ G.ends e = (w,v)

private def grow (A : Edges G) (U : Shore G) : Shore G := by
  classical
  exact univ.filter fun v => ∃ w ∈ U, touching G A v w

private lemma mem_grow (A : Edges G) (U : Shore G) (v : V G) :
    v ∈ grow G A U ↔ ∃ w ∈ U, touching G A v w := by
  simp [grow]

private lemma grow_subset (A : Edges G) (U : Shore G) : U ⊆ grow G A U :=
  fun v hv => (mem_grow G A U v).mpr ⟨v,hv,Or.inl rfl⟩

private lemma grow_stabilizes (A : Edges G) (U : Shore G) :
    grow G A ((grow G A)^[G.n] U) = (grow G A)^[G.n] U := by
  let f := grow G A
  obtain ⟨i,hi,hfix⟩ : ∃ i ≤ G.n, f (f^[i] U) = f^[i] U := by
    by_contra! h
    have hcard (i : ℕ) (hi : i ≤ G.n+1) : i ≤ (f^[i] U).card := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hii : i ≤ G.n := by omega
        have hsub : f^[i] U ⊆ f (f^[i] U) := grow_subset G A _
        have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm (h i hii)⟩)
        rw [iterate_succ_apply']
        exact (ih (by omega)).trans_lt hlt
    have hlarge := hcard (G.n+1) le_rfl
    have hsmall := card_le_univ (f^[G.n+1] U)
    simp only [Fintype.card_fin] at hsmall
    omega
  have hend : f^[G.n] U = f^[i] U := by
    rw [show G.n = (G.n-i)+i by omega,iterate_add_apply]
    exact iterate_fixed hfix _
  change f (f^[G.n] U) = f^[G.n] U
  rw [hend,hfix]

private lemma grow_component (A : Edges G) (u : V G) :
    (grow G A)^[G.n] {u} = G.component A u := by
  let f := grow G A
  let C := f^[G.n] ({u} : Shore G)
  have hsub (i : ℕ) : f^[i] ({u} : Shore G) ⊆ G.component A u := by
    induction i with
    | zero =>
      intro v hv
      have he : v = u := mem_singleton.mp hv
      exact (mem_component_iff G A u v).mpr (he.symm ▸ joined_refl G A u)
    | succ i ih =>
      rw [iterate_succ_apply']
      intro v hv
      obtain ⟨w,hw,ht⟩ := (mem_grow G A _ v).mp hv
      have hj : G.joined A u w := (mem_component_iff G A u w).mp (ih hw)
      refine (mem_component_iff G A u v).mpr (joined_trans G hj ?_)
      rcases ht with rfl | ⟨e,he,hevw | hewv⟩
      · exact joined_refl G A v
      · have he' := joined_of_mem G he
        rw [hevw] at he'
        exact joined_symm G he'
      · have he' := joined_of_mem G he
        rwa [hewv] at he'
  have hu (i : ℕ) : u ∈ f^[i] ({u} : Shore G) := by
    induction i with
    | zero => exact mem_singleton_self u
    | succ i ih => rw [iterate_succ_apply']; exact grow_subset G A _ ih
  have hs : grow G A C = C := grow_stabilizes G A {u}
  have hcut : G.cut A C = ∅ := by
    rw [cut_eq_empty_iff]
    intro e he
    constructor
    · intro hv
      rw [← hs]
      exact (mem_grow G A C _).mpr ⟨_,hv,Or.inr ⟨e,he,Or.inr (Prod.mk.eta.symm)⟩⟩
    · intro hv
      rw [← hs]
      exact (mem_grow G A C _).mpr ⟨_,hv,Or.inr ⟨e,he,Or.inl (Prod.mk.eta.symm)⟩⟩
  refine Subset.antisymm (hsub G.n) fun v hv => ?_
  exact ((joined_iff G A u v).mp ((mem_component_iff G A u v).mp hv) C hcut).mp (hu G.n)

/-- The Boolean matrix contains the diagonal so the reachability mask is monotone. -/
@[expose] def componentReachabilityWord (A : Edges G) (u : V G) : Word := by
  classical
  exact reachabilityWord G.n (adjacencyRows fun v w => decide (touching G A v w)) (setWord {u})

theorem runs_componentReachability (A : Edges G) (u : V G) :
    reachabilityMachine.runs (componentReachabilityWord G A u) (setWord (G.component A u)) := by
  classical
  rw [← grow_component G A u]
  unfold componentReachabilityWord
  exact Machine.runs_adjacency_reachability _ (grow G A)
    (fun U v => by simp only [decide_eq_true_eq,mem_grow,and_comm]) {u} G.n

theorem runs_graphComponentMasks (A : Edges G) (adj : V G → V G → Bool)
    (h : ∀ u v, adj u v = true ↔ G.touching A u v) :
    Machine.componentMasks.runs
      (frameWord (List.replicate G.n true) (maskMatrixWord (adjacencyRows adj)))
      (wordBatch (List.ofFn fun i : V G => setWord (G.component A i))) := by
  have hfix (i : V G) := grow_component G A i
  have hm := Machine.runs_componentMasks adj (grow G A) (fun U v => by
    simp only [h,mem_grow,and_comm])
  simpa only [hfix] using hm

end BoundedWeights.Graph
