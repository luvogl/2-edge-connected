module

public import Model
public import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.ComponentRootedPaths
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents

/-! Order the vertices and edges of each nontrivial component by distance from an endpoint. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

structure ComponentOrder (G : Graph) (P : Edges G) (C : Shore G) where
  rank : V G → ℕ
  first : V G
  last : V G
  first_mem : first ∈ C
  last_mem : last ∈ C
  first_degree : G.degree P first = 1
  last_degree : G.degree P last = 1
  first_rank : rank first = 0
  last_rank : ∀ u ∈ C, rank u ≤ rank last
  rank_injective : (↑C : Set (V G)).InjOn rank
  edge_step : ∀ e ∈ G.componentEdges P C,
    min (rank (G.ends e).1) (rank (G.ends e).2) + 1 = max (rank (G.ends e).1) (rank (G.ends e).2)
  mem_path_iff : ∀ u ∈ C, ∀ v ∈ C, rank u ≤ rank v → ∀ e,
    e ∈ G.path P u v ↔ e ∈ G.componentEdges P C ∧
      rank u < max (rank (G.ends e).1) (rank (G.ends e).2) ∧ max (rank (G.ends e).1) (rank (G.ends e).2) ≤ rank v

variable (G : Graph)

theorem component_order_from_ends {P : Edges G} (hp : G.paths P) {C : Shore G}
    (hC : C ∈ G.components P) {r q : V G} (hr : r ∈ C) (hq : q ∈ C)
    (hrd : G.degree P r = 1) (hqd : G.degree P q = 1) (hspan : G.path P r q = G.componentEdges P C) :
    ∃ o : ComponentOrder G P C, o.first = r ∧ o.rank = fun v => (G.path P r v).card := by
  classical
  let W (u : V G) := G.path P r u
  let rank (u : V G) := (W u).card
  have hJoin (u v : V G) (hu : u ∈ C) (hv : v ∈ C) : G.joined P u v :=
    joined_mono G (fun f hf => ((mem_componentEdges G).mp hf).1) (joined_componentEdges_of_mem G hC hu hv)
  have hW (u : V G) (hu : u ∈ C) : W u ⊆ G.componentEdges P C :=
    path_subset_of_joined G (fun f hf => ((mem_componentEdges G).mp hf).1)
      (joined_componentEdges_of_mem G hC hr hu)
  have hWq : W q = G.componentEdges P C := hspan
  have hOrder {u v : V G} (hu : u ∈ C) (hv : v ∈ C) (hle : rank u ≤ rank v) : W u ⊆ W v := by
    have h₁ : W u ⊆ W q := hWq.symm ▸ hW u hu
    have h₂ : W v ⊆ W q := hWq.symm ▸ hW v hv
    rcases component_root_paths_comparable G hp.1 hC hr hu hv hq h₁ h₂ with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h hle).ge
  have hDiff (u v : V G) (hu : u ∈ C) (hv : v ∈ C) (hle : rank u ≤ rank v) :
      G.path P u v = W v \ W u :=
    component_path_eq_sdiff_of_root_subset G hp.1 hC hr hu hv (hOrder hu hv hle)
  have hinj : (↑C : Set (V G)).InjOn rank := by
    intro u hu v hv heq
    have hsub := hOrder hu hv heq.le
    have hEq : W u = W v := eq_of_subset_of_card_le hsub heq.ge
    have hp0 : G.path P u v = ∅ := by simp [hDiff u v hu hv heq.le,hEq]
    have hj := (path_connected G hp.1 (hJoin u v hu hv)).1
    rw [hp0] at hj
    exact (mem_singleton.mp (((joined_iff G _ _ _).mp hj {u} (by simp [cut])).mp (mem_singleton_self u))).symm
  have hEdge {e : E G} (he : e ∈ G.componentEdges P C) :
      (G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ C := by
    obtain ⟨heP,heC⟩ := (mem_componentEdges G).mp he
    exact ⟨heC,(componentEnds G hC heP).mp heC⟩
  have hStep (e : E G) (he : e ∈ G.componentEdges P C) :
      ∃ a ∈ C, ∃ b ∈ C, rank a = min (rank (G.ends e).1) (rank (G.ends e).2) ∧ rank a + 1 = rank b ∧
        rank b = max (rank (G.ends e).1) (rank (G.ends e).2) ∧ e ∈ W b \ W a := by
    obtain ⟨hu,hv⟩ := hEdge he
    have hh (u v : V G) (hu : u ∈ C) (hv : v ∈ C) (hle : rank u ≤ rank v)
        (heq : G.path P u v = {e}) :
        rank u + 1 = rank v ∧ e ∈ W v \ W u := by
      have h := card_sdiff_of_subset (hOrder hu hv hle)
      have hD : W v \ W u = {e} := (hDiff u v hu hv hle).symm.trans heq
      rw [hD,card_singleton] at h
      have hj : e ∈ W v \ W u := hD ▸ mem_singleton_self e
      change 1 = rank v - rank u at h
      exact ⟨by omega,hj⟩
    have hTedge := path_of_edge G hp.1 ((mem_componentEdges G).mp he).1
    by_cases hle : rank (G.ends e).1 ≤ rank (G.ends e).2
    · obtain ⟨h₁,h₂⟩ := hh _ _ hu hv hle hTedge
      exact ⟨_,hu,_,hv,(min_eq_left hle).symm,h₁,(max_eq_right hle).symm,h₂⟩
    · have hle' := (lt_of_not_ge hle).le
      obtain ⟨h₁,h₂⟩ := hh _ _ hv hu hle' ((path_symm G P _ _).trans hTedge)
      exact ⟨_,hv,_,hu,(min_eq_right hle').symm,h₁,(max_eq_left hle').symm,h₂⟩
  have hMem {e : E G} (he : e ∈ G.componentEdges P C) {u : V G} (hu : u ∈ C) :
      e ∈ W u ↔ max (rank (G.ends e).1) (rank (G.ends e).2) ≤ rank u := by
    obtain ⟨a,ha,b,hb,_,hstep,hmax,hdiff⟩ := hStep e he
    rw [← hmax]
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hdiff
    refine ⟨fun h => ?_,fun h => (hOrder hb hu h) h₁⟩
    by_contra hlt
    have hle : rank u ≤ rank a := by omega
    exact h₂ (hOrder hu ha hle h)
  refine ⟨⟨rank,r,q,hr,hq,hrd,hqd,?_,?_,hinj,?_,?_⟩,rfl,rfl⟩
  · change (G.path P r r).card = 0
    simp [path_self G]
  · intro u hu
    exact card_le_card (hWq.symm ▸ hW u hu)
  · intro e he
    obtain ⟨a,_,b,_,hmin,hstep,hmax,_⟩ := hStep e he
    exact hmin ▸ hmax ▸ hstep
  · intro u hu v hv hle e
    rw [hDiff u v hu hv hle,mem_sdiff]
    constructor
    · intro h
      have he := hW v hv h.1
      exact ⟨he,lt_of_not_ge (fun hn => h.2 ((hMem he hu).mpr hn)),(hMem he hv).mp h.1⟩
    · rintro ⟨he,hl,hr⟩
      exact ⟨(hMem he hv).mpr hr,fun h => (not_le_of_gt hl) ((hMem he hu).mp h)⟩

theorem exists_component_order {P : Edges G} (hp : G.paths P) {C : Shore G}
    (hC : C ∈ G.components P) (hn : (G.componentEdges P C).Nonempty) :
    Nonempty (ComponentOrder G P C) := by
  obtain ⟨r,hr,q,hq,_,hrd,hqd,hspan⟩ := component_is_path G hp hC hn
  obtain ⟨o,_,_⟩ := G.component_order_from_ends hp hC hr hq hrd hqd hspan
  exact ⟨o⟩

theorem component_order_at_endpoint {P : Edges G} (hp : G.paths P) {C : Shore G} (hC : C ∈ G.components P)
    (hn : (G.componentEdges P C).Nonempty) {r : V G} (hr : r ∈ C) (hd : G.degree P r = 1) :
    ∃ o : ComponentOrder G P C, o.first = r ∧ o.rank = fun v => (G.path P r v).card := by
  classical
  obtain ⟨u,hu,v,hv,huv,hud,hvd,hspan⟩ := component_is_path G hp hC hn
  let ends := C.filter (fun w => G.degree P w = 1)
  have hSub : ({u,v} : Shore G) ⊆ ends := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_filter.mpr ⟨hu,hud⟩
    · rw [mem_singleton.mp hw]
      exact mem_filter.mpr ⟨hv,hvd⟩
  have he : ({u,v} : Shore G) = ends := eq_of_subset_of_card_le hSub
    (by rw [card_pair huv,component_degree_one_count G hp hC hn])
  have hm : r ∈ ({u,v} : Shore G) := he.symm ▸ mem_filter.mpr ⟨hr,hd⟩
  rcases mem_insert.mp hm with rfl | hm
  · exact G.component_order_from_ends hp hC hu hv hud hvd hspan
  · rw [mem_singleton.mp hm]
    exact G.component_order_from_ends hp hC hv hu hvd hud ((path_symm G P v u).trans hspan)

lemma ComponentOrder.mem_path_unordered {P : Edges G} {C : Shore G} (o : ComponentOrder G P C)
    {u v : V G} (hu : u ∈ C) (hv : v ∈ C) (e : E G) :
    e ∈ G.path P u v ↔ e ∈ G.componentEdges P C ∧
      min (o.rank u) (o.rank v) < max (o.rank (G.ends e).1) (o.rank (G.ends e).2) ∧
      max (o.rank (G.ends e).1) (o.rank (G.ends e).2) ≤ max (o.rank u) (o.rank v) := by
  rcases le_total (o.rank u) (o.rank v) with h | h
  · simpa only [min_eq_left h,max_eq_right h] using o.mem_path_iff u hu v hv h e
  · rw [path_symm G P u v]
    simpa only [min_eq_right h,max_eq_left h] using o.mem_path_iff v hv u hu h e

lemma ComponentOrder.onPath_rank_between {P : Edges G} {C : Shore G} (o : ComponentOrder G P C)
    (hP : G.forest P) (hC : C ∈ G.components P) {u v w : V G}
    (hu : u ∈ C) (hv : v ∈ C) (h : G.onPath P (G.path P u v) w) :
    w ∈ C ∧ min (o.rank u) (o.rank v) ≤ o.rank w ∧ o.rank w ≤ max (o.rank u) (o.rank v) := by
  have hj : G.joined P u v := joined_mono G (fun _ hf => ((mem_componentEdges G).mp hf).1)
    (joined_componentEdges_of_mem G hC hu hv)
  have hw := onPath_joined G hP hj h
  have hPj := joined_mono G (path_subset G P u v) hw
  have hwC : w ∈ C := (component_eq_of_mem G hC hu) ▸ (mem_component_iff G _ _ _).mpr hPj
  refine ⟨hwC,?_⟩
  by_cases hwu : w = u
  · simp [hwu]
  have hsub : G.path P u w ⊆ G.path P u v := path_subset_of_joined G (path_subset G P u v) hw
  have hwd : 0 < G.degree (G.path P u w) w :=
    card_pos.mpr ((joined_symm G (path_connected G hP hPj).1) {w}
      ⟨mem_singleton_self _,fun he => hwu (mem_singleton.mp he).symm⟩)
  obtain ⟨e,he,hend⟩ := incident_of_positive_degree G hwd
  have heC := ((ComponentOrder.mem_path_unordered G o hu hwC e).mp he).1
  obtain ⟨_,hEl,hEr⟩ := (ComponentOrder.mem_path_unordered G o hu hv e).mp (hsub he)
  have hstep := o.edge_step e heC
  let q := max (o.rank (G.ends e).1) (o.rank (G.ends e).2)
  have hwq : o.rank w = q ∨ o.rank w + 1 = q := by
    rcases hend with h | h <;> rw [← h]
    · rcases le_total (o.rank (G.ends e).1) (o.rank (G.ends e).2) with h | h
      · exact Or.inr (by simpa only [min_eq_left h] using hstep)
      · exact Or.inl (max_eq_left h).symm
    · rcases le_total (o.rank (G.ends e).1) (o.rank (G.ends e).2) with h | h
      · exact Or.inl (max_eq_right h).symm
      · exact Or.inr (by simpa only [min_eq_right h] using hstep)
  change min (o.rank u) (o.rank v) < q at hEl
  change q ≤ max (o.rank u) (o.rank v) at hEr
  omega

end BoundedWeights.Graph
