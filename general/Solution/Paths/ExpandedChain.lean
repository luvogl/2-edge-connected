module

public import Solution.Paths.ChainRanks
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Replace each old path by one free position and put connectors between
these positions. Singleton attachment positions face the other endpoint. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

theorem chainChildRank_joined_iff {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hd : Disjoint F J) (u v : V G) :
    G.chainChildRank (F ∪ J) r J u = G.chainChildRank (F ∪ J) r J v ↔ G.joined F u v := by
  have hJ : J ⊆ F ∪ J := subset_union_right
  have hF : F ⊆ F ∪ J := subset_union_left
  constructor
  · intro h
    apply G.joined_mono (A := G.path (F ∪ J) u v) _ (G.path_connected hT.1 (hT.2 u v)).1
    intro f hf
    rcases mem_union.mp (G.path_subset _ _ _ hf) with hF' | hJ'
    · exact hF'
    · have h' := (G.connectorIndex_path_iff hO hJ hJ' u v).mp hf
      simp [h] at h'
  · intro h
    have aux (a b : V G) (hab : G.chainRank (F ∪ J) r a ≤ G.chainRank (F ∪ J) r b)
        (hj : G.joined F a b) : G.chainChildRank (F ∪ J) r J a = G.chainChildRank (F ∪ J) r J b := by
      have hsub : G.path (F ∪ J) a b ⊆ F := G.path_subset_of_joined hF hj
      let A := G.chainPrefix (F ∪ J) r J (G.chainRank (F ∪ J) r a)
      let B := G.chainPrefix (F ∪ J) r J (G.chainRank (F ∪ J) r b)
      have heq : A = B := by
        apply Subset.antisymm (fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,((mem_filter.mp hf).2).trans hab⟩)
        intro f hf
        obtain ⟨hfJ,hfB⟩ := mem_filter.mp hf
        refine mem_filter.mpr ⟨hfJ,?_⟩
        by_contra! hgt
        have hfP := (hO.path_iff a b f).mpr ⟨hJ hfJ,by simpa only [min_eq_left hab] using hgt,
          by simpa only [max_eq_right hab] using hfB⟩
        exact disjoint_left.mp hd (hsub hfP) hfJ
      rw [G.chainChildRank_eq_prefix hO hJ,G.chainChildRank_eq_prefix hO hJ]
      exact congrArg Finset.card heq
    rcases le_total (G.chainRank (F ∪ J) r u) (G.chainRank (F ∪ J) r v) with hh | hh
    · exact aux u v hh h
    · exact (aux v u hh (G.joined_symm h)).symm

theorem connectorIndex_range {T J : Edges G} {r : V G} (hT : G.forest T) (hO : G.ChainOrder T r)
    (hJ : J ⊆ T) : J.image (G.connectorIndex T r J) = Icc 1 J.card := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,le_rfl⟩⟩,card_le_card (filter_subset _ _)⟩
  · rw [card_image_of_injOn (G.connectorIndex_injective hO hT hJ)]
    simp

@[expose] def terminalRight (F J : Edges G) (r u : V G) : Prop :=
  ∃ f ∈ F, G.chainPosition (F ∪ J) r f = G.chainRank (F ∪ J) r u

@[expose] def expandedEndpoint (F J : Edges G) (r u v : V G) : ℕ :=
  let a := G.chainChildRank (F ∪ J) r J u
  let b := G.chainChildRank (F ∪ J) r J v
  2*a + if (if G.degree F u = 0 then a < b else G.terminalRight F J r u) then 1 else 0

@[expose] def expandedPosition (F J : Edges G) (r : V G) (f : E G) : ℕ :=
  if f ∈ J then 2 * G.connectorIndex (F ∪ J) r J f
  else 2 * G.chainChildRank (F ∪ J) r J (G.ends f).1 + 1

private theorem terminal_has_route_incident {F J : Edges G} (hT : G.tree (F ∪ J))
    {u w : V G} (hj : G.joined F u w) (hne : u ≠ w) :
    ∃ f ∈ G.cut F {u}, f ∈ G.path (F ∪ J) u w := by
  obtain ⟨f,hf⟩ := (G.path_connected (G.forest_mono hT.1 subset_union_left) hj).1 {u}
    ⟨mem_singleton_self _,fun h => hne (mem_singleton.mp h).symm⟩
  have hf' := (G.mem_cut_iff _ _ _).mp hf
  have heq := G.path_eq_of_forest_extension (G.forest_mono hT.1 subset_union_left) hT.1 subset_union_left hj
  exact ⟨f,G.cut_mono (G.path_subset _ _ _) _ hf,heq ▸ hf'.1⟩

private theorem terminalRight_incident {F J : Edges G} {r u : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) :
    G.terminalRight F J r u → ∃ f ∈ G.cut F {u}, G.chainPosition (F ∪ J) r f = G.chainRank (F ∪ J) r u := by
  rintro ⟨f,hf,hpos⟩
  have hu : (G.ends f).1 = u ∨ (G.ends f).2 = u := by
    change max _ _ = _ at hpos
    rcases le_total (G.chainRank (F ∪ J) r (G.ends f).1) (G.chainRank (F ∪ J) r (G.ends f).2) with h | h
    · exact Or.inr (hO.injective ((max_eq_right h).symm.trans hpos))
    · exact Or.inl (hO.injective ((max_eq_left h).symm.trans hpos))
  have hne := G.forest_ends_ne hT.1 (mem_union_left J hf)
  refine ⟨f,(G.mem_cut_iff _ _ _).mpr ⟨hf,?_⟩,hpos⟩
  simp only [mem_singleton]
  intro h
  exact hu.elim (fun h₁ => hne (h₁.trans (h.mp h₁).symm)) (fun h₂ => hne ((h.mpr h₂).trans h₂.symm))

theorem terminalRight_iff_prefix_degree {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (u : V G) :
    G.terminalRight F J r u ↔ 0 < G.degree (F ∩ G.path (F ∪ J) r u) u := by
  have hr : G.chainRank (F ∪ J) r r = 0 := by simp [chainRank,G.path_self]
  constructor
  · intro h
    obtain ⟨f,hf,hpos⟩ := G.terminalRight_incident hT hO h
    obtain ⟨hfF,hcross⟩ := (G.mem_cut_iff _ _ _).mp hf
    have hstep := hO.step f (mem_union_left J hfF)
    have hfP : f ∈ G.path (F ∪ J) r u := (hO.path_iff r u f).mpr ⟨mem_union_left J hfF,
      by rw [hr,Nat.zero_min]; omega,by rw [hr,Nat.zero_max,hpos]⟩
    exact card_pos.mpr ⟨f,(G.mem_cut_iff _ _ _).mpr ⟨mem_inter.mpr ⟨hfF,hfP⟩,hcross⟩⟩
  · intro h
    obtain ⟨f,hf⟩ := card_pos.mp h
    obtain ⟨hf,hcross⟩ := (G.mem_cut_iff _ _ _).mp hf
    obtain ⟨hfF,hfP⟩ := mem_inter.mp hf
    have hpos := ((hO.path_iff r u f).mp hfP).2.2
    rw [hr,Nat.zero_max] at hpos
    have h' : (G.ends f).1 = u ∨ (G.ends f).2 = u := by simp only [mem_singleton] at hcross; tauto
    have hlow : G.chainRank (F ∪ J) r u ≤ G.chainPosition (F ∪ J) r f := by
      rcases h' with h' | h'
      · exact h' ▸ le_max_left _ _
      · exact h' ▸ le_max_right _ _
    exact ⟨f,hfF,le_antisymm hpos hlow⟩

private theorem terminal_on_old_path {F J : Edges G} {r u : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hdeg : G.degree F u ≤ 1) {f : E G} (hf : f ∈ F)
    (hj : G.joined F u (G.ends f).1) : 0 < G.degree F u ∧
      (G.chainPosition (F ∪ J) r f ≤ G.chainRank (F ∪ J) r u ↔ G.terminalRight F J r u) := by
  let T := F ∪ J
  let k := G.chainRank T r
  let p := G.chainPosition T r
  let x := (G.ends f).1
  let y := (G.ends f).2
  have hy : G.joined F u y := G.joined_trans hj (G.joined_of_mem hf)
  have hpos : 0 < G.degree F u := by
    have hne := G.forest_ends_ne hT.1 (mem_union_left J hf)
    by_cases h : x = u
    · exact card_pos.mpr (hy {u} ⟨mem_singleton_self _,fun hyu => hne (h.trans (mem_singleton.mp hyu).symm)⟩)
    · exact card_pos.mpr (hj {u} ⟨mem_singleton_self _,fun hu => h (mem_singleton.mp hu)⟩)
  refine ⟨hpos,?_⟩
  have hposF : p f = max (k x) (k y) := rfl
  have hstep := hO.step f (mem_union_left J hf)
  change min (k x) (k y) + 1 = p f at hstep
  constructor
  · intro hfu
    have hx : k x < k u ∨ k y < k u := by change p f ≤ k u at hfu; omega
    obtain ⟨w,hw,hkw⟩ : ∃ w, G.joined F u w ∧ k w < k u := by
      rcases hx with h | h
      · exact ⟨x,hj,h⟩
      · exact ⟨y,hy,h⟩
    have hne : u ≠ w := fun h => hkw.ne (congrArg k h.symm)
    obtain ⟨a,ha,ha'⟩ := G.terminal_has_route_incident hT hw hne
    have hbetween := ((hO.path_iff _ _ _).mp ha').2
    change min (k u) (k w) < p a ∧ p a ≤ max (k u) (k w) at hbetween
    rw [min_eq_right hkw.le,max_eq_left hkw.le] at hbetween
    have hends := ((G.mem_cut_iff _ _ _).mp ha).2
    simp only [mem_singleton] at hends
    have hpos : k u ≤ p a := by
      have heq : (G.ends a).1 = u ∨ (G.ends a).2 = u := by tauto
      rcases heq with heq | heq
      · exact heq ▸ le_max_left _ _
      · exact heq ▸ le_max_right _ _
    exact ⟨a,((G.mem_cut_iff _ _ _).mp ha).1,le_antisymm hbetween.2 hpos⟩
  · intro h
    by_contra! hfu
    change k u < p f at hfu
    obtain ⟨w,hw,hkw⟩ : ∃ w, G.joined F u w ∧ k u < k w := by
      have h' : k u < k x ∨ k u < k y := by simpa only [hposF,lt_max_iff] using hfu
      exact h'.elim (fun h => ⟨x,hj,h⟩) (fun h => ⟨y,hy,h⟩)
    have hne : u ≠ w := fun h => hkw.ne (congrArg k h)
    obtain ⟨a,ha,ha'⟩ := G.terminal_has_route_incident hT hw hne
    have hbetween := (hO.path_iff _ _ _).mp ha'
    have hbetween' : min (k u) (k w) < p a := hbetween.2.1
    have hpta : k u < p a := by rwa [min_eq_left hkw.le] at hbetween'
    obtain ⟨b,hb,hb'⟩ := G.terminalRight_incident hT hO h
    have hn : a ≠ b := by intro h; subst a; exact hpta.ne hb'.symm
    have hc := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [card_pair hn] at hc
    exact (by omega : ¬ 2 ≤ G.degree F u) hc

theorem expandedPosition_le_iff {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hd : Disjoint F J) (u v : V G) (hu : G.degree F u ≤ 1)
    {f : E G} (hf : f ∈ F ∪ J) :
    G.expandedPosition F J r f ≤ G.expandedEndpoint F J r u v ↔
      G.chainPosition (F ∪ J) r f ≤ G.chainRank (F ∪ J) r u := by
  let k := G.chainRank (F ∪ J) r
  let p := G.chainPosition (F ∪ J) r
  let R := G.chainChildRank (F ∪ J) r J
  let side := if G.degree F u = 0 then R u < R v else G.terminalRight F J r u
  have hside : (if side then (1:ℕ) else 0) ≤ 1 := by split <;> decide
  by_cases hj : f ∈ J
  · have hh := G.connectorIndex_le_iff hO subset_union_right hj u
    change (if f ∈ J then 2*G.connectorIndex (F ∪ J) r J f else _) ≤ 2*R u + (if side then 1 else 0) ↔ p f ≤ k u
    rw [ite_eq_left hj,← hh]
    change _ ↔ G.connectorIndex (F ∪ J) r J f ≤ R u
    omega
  · have hF := (mem_union.mp hf).resolve_right hj
    let x := (G.ends f).1
    let y := (G.ends f).2
    have hxy : R x = R y := (G.chainChildRank_joined_iff hT hO hd x y).mpr (G.joined_of_mem hF)
    have hv (w : V G) (hr : R u < R w) : k u < k w := by
      by_contra! h
      exact hr.not_ge (G.chainChildRank_mono hO subset_union_right h)
    change (if f ∈ J then _ else 2*R x+1) ≤ 2*R u + (if side then 1 else 0) ↔ p f ≤ k u
    rw [ite_eq_right hj]
    rcases lt_trichotomy (R u) (R x) with h | h | h
    · have hl := hv x h
      have hh : k x ≤ p f := le_max_left _ _
      omega
    · have hc := (G.chainChildRank_joined_iff hT hO hd u x).mp h
      obtain ⟨hp,he⟩ := G.terminal_on_old_path hT hO hu hF hc
      change p f ≤ k u ↔ G.terminalRight F J r u at he
      have hs : side ↔ G.terminalRight F J r u := by simp [side,Nat.ne_of_gt hp]
      refine Iff.trans ?_ he.symm
      by_cases hh : side
      · refine ⟨fun _ => hs.mp hh,fun _ => ?_⟩
        have h₁ : (if side then (1 : ℕ) else 0) = 1 := ite_eq_left hh
        change 2*R x+1 ≤ 2*R u + (if side then 1 else 0)
        omega
      · have hn : ¬ G.terminalRight F J r u := fun h => hh (hs.mpr h)
        refine ⟨fun hle => False.elim ?_,fun hr => (hn hr).elim⟩
        have h₀ : (if side then (1 : ℕ) else 0) = 0 := ite_eq_right hh
        change 2*R x+1 ≤ 2*R u + (if side then 1 else 0) at hle
        omega
    · have hkx : k x < k u := by
        by_contra! hn
        exact h.not_ge (G.chainChildRank_mono hO subset_union_right hn)
      have hky : k y < k u := by
        by_contra! hn
        have hle : R u ≤ R y := G.chainChildRank_mono hO subset_union_right hn
        omega
      have hf' : p f ≤ k u := max_le hkx.le hky.le
      omega

theorem expandedPosition_path_iff {F J : Edges G} {r : V G} (hT : G.tree (F ∪ J))
    (hO : G.ChainOrder (F ∪ J) r) (hd : Disjoint F J) {e f : E G} (he : G.localTerminals F e)
    (hf : f ∈ F ∪ J) : f ∈ G.route (F ∪ J) e ↔
    G.expandedPosition F J r f ∈ Ioc
      (min (G.expandedEndpoint F J r (G.ends e).1 (G.ends e).2) (G.expandedEndpoint F J r (G.ends e).2 (G.ends e).1))
      (max (G.expandedEndpoint F J r (G.ends e).1 (G.ends e).2) (G.expandedEndpoint F J r (G.ends e).2 (G.ends e).1)) := by
  rw [route,hO.path_iff,mem_Ioc,min_lt_iff,min_lt_iff,le_max_iff,le_max_iff]
  simp only [hf,true_and,← not_le,
    G.expandedPosition_le_iff hT hO hd (G.ends e).1 (G.ends e).2 he.1 hf,
    G.expandedPosition_le_iff hT hO hd (G.ends e).2 (G.ends e).1 he.2 hf]

end WeightedECSS.Graph
