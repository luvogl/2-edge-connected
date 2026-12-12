module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.ForestPaths

/-! Relabel the vertices and edges of an undirected graph and scale all prices. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

structure ScaledRelabeling (G N : Graph) where
  vertices : V G ≃ V N
  edges : E G ≃ E N
  scale : ℚ
  scale_pos : 0 < scale
  endpoints : ∀ e : E G,
    N.ends (edges e) = (vertices (G.ends e).1,vertices (G.ends e).2) ∨
      N.ends (edges e) = (vertices (G.ends e).2,vertices (G.ends e).1)
  prices : ∀ e : E G, N.c (edges e) = scale*G.c e

namespace ScaledRelabeling

variable {G N : Graph} (f : ScaledRelabeling G N)

@[expose] def edgeSet (A : Edges G) : Edges N := A.map f.edges.toEmbedding
@[expose] def shore (S : Shore G) : Shore N := S.map f.vertices.toEmbedding
@[expose] def point (x : Point G) : Point N := x ∘ f.edges.symm

lemma edgeSet_mem (A : Edges G) (e : E G) : f.edges e ∈ f.edgeSet A ↔ e ∈ A := by
  simp only [edgeSet,mem_map_equiv,Equiv.symm_apply_apply]

lemma shore_mem (S : Shore G) (v : V G) : f.vertices v ∈ f.shore S ↔ v ∈ S := by
  simp only [shore,mem_map_equiv,Equiv.symm_apply_apply]

lemma shore_surjective : Function.Surjective f.shore := by
  intro S
  refine ⟨S.map f.vertices.symm.toEmbedding,?_⟩
  ext u
  simp only [shore,mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

lemma edgeSet_subset (A B : Edges G) : f.edgeSet A ⊆ f.edgeSet B ↔ A ⊆ B := by
  constructor
  · intro h e he
    exact (f.edgeSet_mem B e).mp (h ((f.edgeSet_mem A e).mpr he))
  · intro h e he
    obtain ⟨j,rfl⟩ := f.edges.surjective e
    exact (f.edgeSet_mem B j).mpr (h ((f.edgeSet_mem A j).mp he))

lemma edgeSet_injective : Function.Injective f.edgeSet := by
  intro A B h
  exact Subset.antisymm ((f.edgeSet_subset A B).mp h.le) ((f.edgeSet_subset B A).mp h.ge)

lemma cut_map (A : Edges G) (S : Shore G) : N.cut (f.edgeSet A) (f.shore S) = f.edgeSet (G.cut A S) := by
  ext e
  obtain ⟨j,rfl⟩ := f.edges.surjective e
  rw [f.edgeSet_mem (G.cut A S) j,Graph.mem_cut_iff,Graph.mem_cut_iff,f.edgeSet_mem]
  rcases f.endpoints j with h | h
  · simp only [h,f.shore_mem]
  · simp only [h,f.shore_mem,iff_comm]

lemma joined_map (A : Edges G) (u v : V G) :
    N.joined (f.edgeSet A) (f.vertices u) (f.vertices v) ↔ G.joined A u v := by
  rw [Graph.joined_iff,Graph.joined_iff]
  constructor
  · intro h S hS
    have hc : N.cut (f.edgeSet A) (f.shore S) = ∅ := by rw [f.cut_map,hS]; rfl
    simpa only [f.shore_mem] using h (f.shore S) hc
  · intro h S hc
    obtain ⟨S,rfl⟩ := f.shore_surjective S
    have hN := f.cut_map A S
    rw [hc] at hN
    have hG : G.cut A S = ∅ := f.edgeSet_injective hN.symm
    simpa only [f.shore_mem] using h S hG

lemma erase_map (A : Edges G) (e : E G) :
    (f.edgeSet A).erase (f.edges e) = f.edgeSet (A.erase e) :=
  (map_erase f.edges.toEmbedding A e).symm

lemma bridge_map (A : Edges G) (e : E G) : N.bridge (f.edgeSet A) (f.edges e) ↔ G.bridge A e := by
  unfold Graph.bridge
  rw [f.edgeSet_mem,f.erase_map]
  rcases f.endpoints e with he | he
  · simp only [he,f.joined_map]
  · simp only [he,f.joined_map]
    exact and_congr_right fun _ => not_congr ⟨Graph.joined_symm G,Graph.joined_symm G⟩

lemma tree_map (A : Edges G) : N.tree (f.edgeSet A) ↔ G.tree A := by
  constructor
  · intro h
    refine ⟨fun e he => (f.bridge_map A e).mp (h.1 _ ((f.edgeSet_mem A e).mpr he)),?_⟩
    exact fun u v => (f.joined_map A u v).mp (h.2 _ _)
  · intro h
    constructor
    · intro e he
      obtain ⟨j,rfl⟩ := f.edges.surjective e
      exact (f.bridge_map A j).mpr (h.1 _ ((f.edgeSet_mem A j).mp he))
    · intro u v
      obtain ⟨u,rfl⟩ := f.vertices.surjective u
      obtain ⟨v,rfl⟩ := f.vertices.surjective v
      exact (f.joined_map A u v).mpr (h.2 u v)

lemma path_map (A : Edges G) (u v : V G) :
    N.path (f.edgeSet A) (f.vertices u) (f.vertices v) = f.edgeSet (G.path A u v) := by
  ext e
  obtain ⟨j,rfl⟩ := f.edges.surjective e
  simp only [Graph.path,mem_filter,f.edgeSet_mem,f.erase_map,f.joined_map]

lemma route_map (T : Edges G) (e : E G) : N.route (f.edgeSet T) (f.edges e) = f.edgeSet (G.route T e) := by
  unfold Graph.route
  rcases f.endpoints e with he | he
  · simp only [he,f.path_map]
  · rw [he,f.path_map,Graph.path_symm]

lemma free_map : f.edgeSet G.free = N.free := by
  ext e
  obtain ⟨j,rfl⟩ := f.edges.surjective e
  simp only [f.edgeSet_mem,Graph.mem_free_iff,f.prices,mul_eq_zero,f.scale_pos.ne',false_or]

lemma links_map : f.edgeSet G.links = N.links := by
  ext e
  obtain ⟨j,rfl⟩ := f.edges.surjective e
  simp only [f.edgeSet_mem,Graph.mem_links_iff,f.prices]
  exact ⟨fun h => mul_ne_zero f.scale_pos.ne' h,fun h he => h (by rw [he,mul_zero])⟩

lemma treeFor_map (T : Edges G) : N.treeFor (f.edgeSet T) ↔ G.treeFor T := by
  unfold Graph.treeFor
  rw [f.tree_map,← f.free_map,f.edgeSet_subset]

lemma point_apply (x : Point G) (e : E G) : f.point x (f.edges e) = x e := by
  simp only [point,Function.comp_apply,Equiv.symm_apply_apply]

lemma spend_map (x : Point G) (A : Edges G) : N.spend (f.point x) (f.edgeSet A) = f.scale*G.spend x A := by
  simp only [Graph.spend,edgeSet,sum_map,Equiv.toEmbedding_apply,f.prices,Rat.cast_mul,
    f.point_apply,mul_sum,mul_assoc]

lemma spend_total_map (x : Point G) : N.z (f.point x) = f.scale * G.z x := by
  simpa only [Graph.z,f.links_map] using f.spend_map x G.links

lemma proper_map (S : Shore G) : N.proper (f.shore S) ↔ G.proper S := by
  unfold Graph.proper
  constructor
  · rintro ⟨⟨u,hu⟩,hne⟩
    obtain ⟨v,rfl⟩ := f.vertices.surjective u
    exact ⟨⟨v,(f.shore_mem S v).mp hu⟩,fun he => hne (by rw [he,shore,map_univ_equiv])⟩
  · rintro ⟨⟨u,hu⟩,hne⟩
    refine ⟨⟨f.vertices u,(f.shore_mem S u).mpr hu⟩,?_⟩
    intro he
    apply hne
    exact eq_univ_of_forall fun u => (f.shore_mem S u).mp (he.symm ▸ mem_univ _)

lemma cutFeasible_map (x : Point G) (hx : G.cutFeasible x) : N.cutFeasible (f.point x) := by
  obtain ⟨hBox,hCuts⟩ := (cutFeasible_iff_capacity G x).mp hx
  refine (cutFeasible_iff_capacity N _).mpr ⟨?_,?_⟩
  · intro e he
    obtain ⟨j,rfl⟩ := f.edges.surjective e
    rw [f.point_apply,← f.links_map,f.edgeSet_mem] at *
    exact hBox j he
  · intro S hs
    obtain ⟨R,rfl⟩ := f.shore_surjective S
    have h := hCuts R ((f.proper_map R).mp hs)
    rw [← f.free_map,← f.links_map,f.cut_map,f.cut_map]
    simpa only [edgeSet,card_map,sum_map,Equiv.toEmbedding_apply,f.point_apply] using h

end ScaledRelabeling
end BoundedWeights
