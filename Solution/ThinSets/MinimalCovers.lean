module

public import Model
import Solution.Graph.ForestPaths
import Solution.Graph.RootedSegments

/-! Choose the minimal covering subfamilies used in the dependency graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

lemma exists_shadow_apices {T : Edges G} (hT : G.tree T) (r : V G)
    (W : Finset (Edges G)) (hW : ∀ P ∈ W, G.shadow T P) :
    ∃ apex : Edges G → V G, ∀ P ∈ W,
      ∃ u v, P = G.path T u v ∧ G.path T r (apex P) = G.path T r u ∩ G.path T r v := by
  classical
  have h (P : Edges G) (hp : P ∈ W) : ∃ a u v, P = G.path T u v ∧
      G.path T r a = G.path T r u ∩ G.path T r v := by
    obtain ⟨u,v,hpath⟩ := (hW P hp).2.1
    obtain ⟨a,ha⟩ := common_root_path G hT r u v
    exact ⟨a,u,v,hpath,ha⟩
  let apex (P : Edges G) := if hp : P ∈ W then (h P hp).choose else r
  exact ⟨apex,fun P hp => by simpa only [apex,dite_eq_left hp] using (h P hp).choose_spec⟩

private def shadowsBelow (T : Edges G) (r : V G) (W : Finset (Edges G))
    (apex : Edges G → V G) (a : V G) : Finset (Edges G) :=
  W.filter (fun P => G.path T r a ⊆ G.path T r (apex P))

/-- Among the covers below the deepest possible ancestor, choose a minimum-cardinality cover. -/
theorem exists_lowest_minimal_cover {T : Edges G} (r top : V G)
    (W : Finset (Edges G)) (S : Edges G) (hcover : S ⊆ W.biUnion id) (apex : Edges G → V G) :
    ∃ a F,
      G.path T r a ⊆ G.path T r top ∧ F ⊆ W ∧
      (∀ P ∈ F, G.path T r a ⊆ G.path T r (apex P)) ∧ S ⊆ F.biUnion id ∧
      (∀ z, G.path T r z ⊆ G.path T r top →
        (∃ H ⊆ W, (∀ P ∈ H, G.path T r z ⊆ G.path T r (apex P)) ∧ S ⊆ H.biUnion id) →
        (G.path T r z).card ≤ (G.path T r a).card) ∧
      ∀ P ∈ F, ∃ f ∈ S, f ∈ P ∧ ∀ Q ∈ F, Q ≠ P → f ∉ Q := by
  classical
  let candidates := (univ : Shore G).filter (fun a => G.path T r a ⊆ G.path T r top ∧
    S ⊆ (shadowsBelow G T r W apex a).biUnion id)
  have hroot : shadowsBelow G T r W apex r = W := by
    simp [shadowsBelow,path_self G]
  have hn : candidates.Nonempty := ⟨r,mem_filter.mpr ⟨mem_univ _,by simp [path_self G],hroot.symm ▸ hcover⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image candidates (fun a => (G.path T r a).card) hn
  obtain ⟨_,hat,hac⟩ := mem_filter.mp ha
  let Ws := shadowsBelow G T r W apex a
  let covers := Ws.powerset.filter (fun F => S ⊆ F.biUnion id)
  have hc : covers.Nonempty := ⟨Ws,mem_filter.mpr ⟨mem_powerset_self _,hac⟩⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image covers card hc
  obtain ⟨hFW,hFS⟩ := mem_filter.mp hF
  have hFW := mem_powerset.mp hFW
  refine ⟨a,F,hat,hFW.trans (filter_subset _ _),fun P hP => (mem_filter.mp (hFW hP)).2,hFS,?_,?_⟩
  · intro z hzt hz
    obtain ⟨H,hHW,hbelow,hHS⟩ := hz
    have hzC : z ∈ candidates := by
      refine mem_filter.mpr ⟨mem_univ _,hzt,?_⟩
      intro e he
      obtain ⟨P,hP,heP⟩ := mem_biUnion.mp (hHS he)
      exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hHW hP,hbelow P hP⟩,heP⟩
    exact hmax z hzC
  · intro P hP
    by_contra hn
    have hem : F.erase P ∈ covers := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hFW),?_⟩
      intro f hf
      obtain ⟨Q,hQ,hfQ⟩ := mem_biUnion.mp (hFS hf)
      by_cases hne : Q = P
      · subst Q
        by_contra h
        apply hn
        exact ⟨f,hf,hfQ,fun Q hQ hne hfQ => h (mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨hne,hQ⟩,hfQ⟩)⟩
      · exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨hne,hQ⟩,hfQ⟩
    exact (not_lt_of_ge (hmin _ hem)) (card_lt_card (erase_ssubset hP))

end BoundedWeights
