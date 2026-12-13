module

public import Solution.Banks.PathOrientation
public import Solution.Graph.PathOrder
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
import Mathlib.Tactic

/-! Give each quotient chain a disjoint integer interval, with one coordinate per child. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def localPathRank {P : Edges G} (hP : G.paths P) (v : V G) : ℕ :=
  (G.path P (G.pathRoot hP v) v).card

@[expose] def bankPathRank {P : Edges G} (hP : G.paths P) (v : V G) : ℕ :=
  ((G.pathRoot hP v).val)*(G.m+3) + G.localPathRank hP v

@[expose] def bankPathPosition {P : Edges G} (hP : G.paths P) (e : E G) : ℕ :=
  max (G.bankPathRank hP (G.ends e).1) (G.bankPathRank hP (G.ends e).2)

theorem local_path_rank_le {P : Edges G} (hP : G.paths P) (v : V G) :
    G.localPathRank hP v ≤ G.m :=
  (card_le_card (G.path_subset _ _ _)).trans (by simpa using card_le_univ P)

theorem path_root_joined_iff {P : Edges G} (hP : G.paths P) (u v : V G) :
    G.pathRoot hP u = G.pathRoot hP v ↔ G.joined P u v := by
  refine ⟨fun h => ?_,G.pathRoot_eq hP⟩
  have hu := (G.mem_component_iff _ _ _).mp (G.pathRoot_mem hP u)
  have hv := (G.mem_component_iff _ _ _).mp (G.pathRoot_mem hP v)
  exact G.joined_trans (h ▸ hu) (G.joined_symm hv)

theorem separated_path_ranks_lt {P : Edges G} (hP : G.paths P) {u v : V G}
    (h : G.pathRoot hP u < G.pathRoot hP v) :
    G.bankPathRank hP u + 2 < G.bankPathRank hP v := by
  have hStart : ((G.pathRoot hP u).val+1)*(G.m+3) ≤ (G.pathRoot hP v).val*(G.m+3) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr h)
  have g := G.local_path_rank_le hP u
  unfold bankPathRank
  rw [Nat.add_mul,one_mul] at hStart
  omega

private theorem component_order_at_root {P : Edges G} (hP : G.paths P) {v : V G}
    (hn : (G.componentEdges P (G.component P v)).Nonempty) :
    ∃ o : ComponentOrder G P (G.component P v), o.first = G.pathRoot hP v ∧
      ∀ u ∈ G.component P v, o.rank u = G.localPathRank hP u := by
  let C := G.component P v
  let r := G.pathRoot hP v
  have hC : C ∈ G.components P := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hr : r ∈ C := G.pathRoot_mem hP v
  have hD : G.degree P r = 1 := by
    have hUp := G.pathRoot_degree hP v
    have hCount := G.component_degree_one_count hP hC hn
    obtain ⟨z,hz⟩ := card_pos.mp (hCount.symm ▸ (by decide : 0 < 2))
    have hzD := (mem_filter.mp hz).1
    have hz1 := (mem_filter.mp hz).2
    by_cases hzEq : z = r
    · exact hzEq ▸ hz1
    · have hJ := G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1)
        (G.joined_componentEdges_of_mem hC hr hzD)
      have hd : 0 < G.degree P r := card_pos.mpr (hJ {r} ⟨mem_singleton_self _,by simp [hzEq]⟩)
      change G.degree P r ≤ 1 at hUp
      omega
  obtain ⟨o,hFirst,hRank⟩ := G.component_order_at_endpoint hP hC hn hr hD
  refine ⟨o,hFirst,fun u hu => ?_⟩
  have hRoot := G.pathRoot_eq hP ((G.mem_component_iff _ _ _).mp hu)
  simp only [hRank,localPathRank,← hRoot,r]

private theorem joined_path_component_nonempty {P : Edges G} {u v : V G}
    (h : G.joined P u v) (hne : u ≠ v) : (G.componentEdges P (G.component P u)).Nonempty := by
  have hC : G.component P u ∈ G.components P := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
  have hu : u ∈ G.component P u := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hv : v ∈ G.component P u := (G.mem_component_iff _ _ _).mpr h
  have hh := G.joined_componentEdges_of_mem hC hu hv
  exact (hh {u} ⟨mem_singleton_self _,by simp [hne.symm]⟩).mono (filter_subset _ _)

theorem bank_path_rank_injective {P : Edges G} (hP : G.paths P) : Function.Injective (G.bankPathRank hP) := by
  intro u v he
  have hr : G.pathRoot hP u = G.pathRoot hP v := by
    rcases lt_trichotomy (G.pathRoot hP u) (G.pathRoot hP v) with h | h | h
    · have hh := G.separated_path_ranks_lt hP h
      omega
    · exact h
    · have hh := G.separated_path_ranks_lt hP h
      omega
  by_contra hn
  have hj := (G.path_root_joined_iff hP _ _).mp hr
  have hC := G.joined_path_component_nonempty hj hn
  obtain ⟨o,_,ho⟩ := G.component_order_at_root hP hC
  have hu : u ∈ G.component P u := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hv : v ∈ G.component P u := (G.mem_component_iff _ _ _).mpr hj
  apply hn (o.rank_injective hu hv _)
  rw [ho u hu,ho v hv]
  unfold bankPathRank at he
  rw [hr] at he
  omega

theorem bank_path_edge_step {P : Edges G} (hP : G.paths P) {e : E G} (he : e ∈ P) :
    min (G.bankPathRank hP (G.ends e).1) (G.bankPathRank hP (G.ends e).2) + 1 = G.bankPathPosition hP e := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  have heP : e ∈ G.componentEdges P (G.component P u) :=
    G.mem_componentEdges.mpr ⟨he,(G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)⟩
  obtain ⟨o,_,ho⟩ := G.component_order_at_root hP ⟨e,heP⟩
  have hu : u ∈ G.component P u := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hv : v ∈ G.component P u := (G.mem_component_iff _ _ _).mpr (G.joined_of_mem he)
  have hh := o.edge_step e heP
  rw [ho u hu,ho v hv] at hh
  change min (G.localPathRank hP (G.ends e).1) (G.localPathRank hP (G.ends e).2) + 1 =
    max (G.localPathRank hP (G.ends e).1) (G.localPathRank hP (G.ends e).2) at hh
  have hRoot := G.pathRoot_eq hP (G.joined_of_mem he)
  unfold bankPathPosition bankPathRank
  rw [hRoot]
  omega

theorem bank_path_position_injective {P : Edges G} (hP : G.paths P) :
    Set.InjOn (G.bankPathPosition hP) (P : Set (E G)) := by
  intro e he f hf hEq
  have h1 := G.bank_path_edge_step hP he
  have h2 := G.bank_path_edge_step hP hf
  unfold bankPathPosition at *
  have hMin : min (G.bankPathRank hP (G.ends e).1) (G.bankPathRank hP (G.ends e).2) =
      min (G.bankPathRank hP (G.ends f).1) (G.bankPathRank hP (G.ends f).2) := by omega
  have inj := G.bank_path_rank_injective hP
  have hEnds :
      ((G.ends e).1 = (G.ends f).1 ∧ (G.ends e).2 = (G.ends f).2) ∨
      ((G.ends e).1 = (G.ends f).2 ∧ (G.ends e).2 = (G.ends f).1) := by
    rcases le_total (G.bankPathRank hP (G.ends e).1) (G.bankPathRank hP (G.ends e).2) with h | h <;>
      rcases le_total (G.bankPathRank hP (G.ends f).1) (G.bankPathRank hP (G.ends f).2) with j | j
    · rw [min_eq_left h,min_eq_left j] at hMin
      rw [max_eq_right h,max_eq_right j] at hEq
      exact Or.inl ⟨inj hMin,inj hEq⟩
    · rw [min_eq_left h,min_eq_right j] at hMin
      rw [max_eq_right h,max_eq_left j] at hEq
      exact Or.inr ⟨inj hMin,inj hEq⟩
    · rw [min_eq_right h,min_eq_left j] at hMin
      rw [max_eq_left h,max_eq_right j] at hEq
      exact Or.inr ⟨inj hEq,inj hMin⟩
    · rw [min_eq_right h,min_eq_right j] at hMin
      rw [max_eq_left h,max_eq_left j] at hEq
      exact Or.inl ⟨inj hEq,inj hMin⟩
  by_contra hNe
  have hJ := G.joined_of_mem (mem_erase.mpr ⟨Ne.symm hNe,hf⟩)
  apply (hP.1 e he).2
  rcases hEnds with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ha.symm ▸ hb.symm ▸ hJ
  · exact ha.symm ▸ hb.symm ▸ G.joined_symm hJ

theorem bank_path_route_iff {P : Edges G} (hP : G.paths P) {u v : V G}
    (hJ : G.joined P u v) (hN : u ≠ v) (e : E G) :
    e ∈ G.path P u v ↔ e ∈ G.componentEdges P (G.component P u) ∧
      min (G.bankPathRank hP u) (G.bankPathRank hP v) < G.bankPathPosition hP e ∧
      G.bankPathPosition hP e ≤ max (G.bankPathRank hP u) (G.bankPathRank hP v) := by
  let C := G.component P u
  obtain ⟨o,_,ho⟩ := G.component_order_at_root hP (G.joined_path_component_nonempty hJ hN)
  have hu : u ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hv : v ∈ C := (G.mem_component_iff _ _ _).mpr hJ
  rw [ComponentOrder.mem_path_unordered G o hu hv]
  apply and_congr_right
  intro he
  obtain ⟨he,hL⟩ := G.mem_componentEdges.mp he
  have hC : C ∈ G.components P := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
  have hR := (G.componentEnds hC he).mp hL
  rw [ho u hu,ho v hv,ho _ hL,ho _ hR]
  have h₀ := G.pathRoot_eq hP hJ
  have h₁ := G.pathRoot_eq hP ((G.mem_component_iff _ _ _).mp hL)
  have h₂ := G.pathRoot_eq hP ((G.mem_component_iff _ _ _).mp hR)
  unfold bankPathPosition bankPathRank
  rw [← h₀,← h₁,← h₂]
  omega

theorem chain_vertex_at_rank {P : Edges G} (hP : G.paths P) {u v : V G} (hJ : G.joined P u v) (hN : u ≠ v)
    {t : ℕ} (ht₁ : min (G.bankPathRank hP u) (G.bankPathRank hP v) ≤ t)
    (ht₂ : t ≤ max (G.bankPathRank hP u) (G.bankPathRank hP v)) :
    ∃ w ∈ G.component P u, G.bankPathRank hP w = t := by
  let C := G.component P u
  let r := G.pathRoot hP u
  let b := r.val*(G.m+3)
  have hC : C ∈ G.components P := (G.mem_components_iff _ _).mpr ⟨u,rfl⟩
  have hu : u ∈ C := (G.mem_component_iff _ _ _).mpr (G.joined_refl _ _)
  have hv : v ∈ C := (G.mem_component_iff _ _ _).mpr hJ
  have hNn := G.joined_path_component_nonempty hJ hN
  obtain ⟨o,hFirst,ho⟩ := G.component_order_at_root hP hNn
  have hI : Set.InjOn (G.localPathRank hP) (C : Set (V G)) := by
    intro x hx y hy he
    exact o.rank_injective hx hy ((ho x hx).trans (he.trans (ho y hy).symm))
  have hLt (x : V G) (hx : x ∈ C) : G.localPathRank hP x < C.card := by
    have hh := G.card_componentEdges_add_one hP.1 hC
    have h := G.path_subset_of_joined (fun f hf => (G.mem_componentEdges.mp hf).1)
      (G.joined_componentEdges_of_mem hC (G.pathRoot_mem hP u) hx)
    have hLe := card_le_card h
    have hRoot := G.pathRoot_eq hP ((G.mem_component_iff _ _ _).mp hx)
    rw [hRoot] at hLe
    change G.localPathRank hP x ≤ _ at hLe
    omega
  have hImage : C.image (G.localPathRank hP) = range C.card := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (hLt x hx)
    · rw [card_image_of_injOn hI,card_range]
  have hb (x : V G) (hx : x ∈ C) : G.bankPathRank hP x = b + G.localPathRank hP x := by
    unfold bankPathRank
    rw [← G.pathRoot_eq hP ((G.mem_component_iff _ _ _).mp hx)]
  rw [hb u hu,hb v hv] at ht₁ ht₂
  have ht : t-b ∈ range C.card := mem_range.mpr (by have := hLt u hu; have := hLt v hv; omega)
  rw [← hImage] at ht
  obtain ⟨x,hx,he⟩ := mem_image.mp ht
  refine ⟨x,hx,?_⟩
  rw [hb x hx,he]
  omega

theorem chain_bank_at_position {P : Edges G} (hP : G.paths P) {u v : V G} (hJ : G.joined P u v) (hN : u ≠ v)
    {t : ℕ} (ht₁ : min (G.bankPathRank hP u) (G.bankPathRank hP v) < t)
    (ht₂ : t ≤ max (G.bankPathRank hP u) (G.bankPathRank hP v)) :
    ∃ e ∈ G.path P u v, G.bankPathPosition hP e = t := by
  have hl : min (G.bankPathRank hP u) (G.bankPathRank hP v) ≤ t-1 := by omega
  obtain ⟨x,hx,hxR⟩ := G.chain_vertex_at_rank hP hJ hN hl (by omega : t-1 ≤ _)
  obtain ⟨y,hy,hyR⟩ := G.chain_vertex_at_rank hP hJ hN (Nat.le_of_lt ht₁) ht₂
  have hxy := G.joined_trans (G.joined_symm ((G.mem_component_iff _ _ _).mp hx))
    ((G.mem_component_iff _ _ _).mp hy)
  have hn : x ≠ y := by intro h; rw [h,hyR] at hxR; omega
  have hp := (G.path_connected hP.1 hxy).1
  obtain ⟨e,he⟩ := hp {x} ⟨mem_singleton_self _,by simp [hn.symm]⟩
  have heP := ((G.mem_cut_iff _ _ _).mp he).1
  have hPos := (G.bank_path_route_iff hP hxy hn e).mp heP
  rw [hxR,hyR] at hPos
  have heEq : G.bankPathPosition hP e = t := by omega
  have heG : e ∈ G.componentEdges P (G.component P u) := by
    rw [(G.component_eq_iff _ _ _).mpr ((G.mem_component_iff _ _ _).mp hx)]
    exact hPos.1
  exact ⟨e,(G.bank_path_route_iff hP hJ hN e).mpr ⟨heG,heEq.symm ▸ ht₁,heEq.symm ▸ ht₂⟩,heEq⟩

theorem bank_path_position_incident {P : Edges G} (hP : G.paths P) {e : E G} (he : e ∈ P) (v : V G) :
    e ∈ G.cut P {v} ↔ (G.bankPathPosition hP e = G.bankPathRank hP v ∨
      G.bankPathPosition hP e = G.bankPathRank hP v + 1) := by
  have hStep := G.bank_path_edge_step hP he
  have hN := G.forest_ends_ne hP.1 he
  have hInj := G.bank_path_rank_injective hP
  have hEq : G.bankPathRank hP (G.ends e).1 ≠ G.bankPathRank hP (G.ends e).2 := hInj.ne hN
  rw [G.mem_cut_iff]
  simp only [mem_singleton,he,true_and]
  have hEnds : (¬ ((G.ends e).1 = v ↔ (G.ends e).2 = v)) ↔
      (G.ends e).1 = v ∨ (G.ends e).2 = v := by
    constructor
    · intro h
      by_cases hl : (G.ends e).1 = v
      · exact Or.inl hl
      · exact Or.inr (by by_contra hn; exact h (iff_of_false hl hn))
    · rintro (hl | hr) hh
      · exact hN (hl.trans (hh.mp hl).symm)
      · exact hN ((hh.mpr hr).trans hr.symm)
  rw [hEnds]
  have hl : (G.ends e).1 = v ↔ G.bankPathRank hP (G.ends e).1 = G.bankPathRank hP v :=
    hInj.eq_iff.symm
  have hr : (G.ends e).2 = v ↔ G.bankPathRank hP (G.ends e).2 = G.bankPathRank hP v :=
    hInj.eq_iff.symm
  rw [hl,hr]
  unfold bankPathPosition at *
  omega

theorem forest_label_cuts_ends {P : Edges G} (hP : G.forest P) {e : E G} (he : e ∈ P) :
    e ∈ G.cut P {(G.ends e).1} ∧ e ∈ G.cut P {(G.ends e).2} := by
  have hn := G.forest_ends_ne hP he
  refine ⟨(G.mem_cut_iff _ _ _).mpr ⟨he,?_⟩,(G.mem_cut_iff _ _ _).mpr ⟨he,?_⟩⟩ <;>
    simp only [mem_singleton] <;> simp [hn,hn.symm]

end WeightedECSS.Graph
