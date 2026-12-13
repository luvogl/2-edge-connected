module

public import Solution.Paths.BlockDefinitions
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges
import Solution.Graph.ForestPaths
import Solution.Graph.PathComponents
import Solution.Graph.PathOrder
import Solution.Paths.QuotientBlocks

/-! Retain up to two links attaining the extreme attachment positions at a path. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

lemma mem_positions {X : Edges G} {C : Shore G} {B : Groups G} {a : V G} :
    a ∈ G.positions X C B ↔ a ∈ C ∧ ∃ e ∈ X, ∃ b : Bool,
      (G.arcEnds (e,b)).1 = a ∧ (G.arcEnds (e,b)).2 ∈ B.biUnion id := by
  classical
  simp only [positions, mem_filter, mem_univ, true_and]

lemma extremes_mono {P X U Y : Edges G} {C : Shore G} {B : Groups G}
    (hUY : U ⊆ Y) (h : G.extremes P X U C B) : G.extremes P X Y C B := by
  have hsub : G.positions U C B ⊆ G.positions Y C B := by
    intro a ha
    obtain ⟨hC,e,he,b,h₁,h₂⟩ := (mem_positions G).mp ha
    exact (mem_positions G).mpr ⟨hC,e,hUY he,b,h₁,h₂⟩
  obtain ⟨u,hu,w,hw,hspan⟩ := h
  exact ⟨u,hsub hu,w,hsub hw,hspan⟩

lemma extremes_trans {P X Y Z : Edges G} (hp : G.paths P) {C : Shore G} {B : Groups G}
    (hC : C ∈ G.components P) (hXY : G.extremes P X Y C B) (hYZ : G.extremes P Y Z C B) :
    G.extremes P X Z C B := by
  classical
  obtain ⟨u,hu,v,hv,hFirst⟩ := hXY
  obtain ⟨p,hpPos,q,hq,hLast⟩ := hYZ
  let between (u v w : V G) := w = u ∨ w = v ∨ G.onPath P (G.path P u v) w
  have hc {A : Edges G} {w : V G} (hw : w ∈ G.positions A C B) : w ∈ C := ((mem_positions G).mp hw).1
  refine ⟨p,hpPos,q,hq,fun a ha => ?_⟩
  rcases (G.componentEdges P C).eq_empty_or_nonempty with he | he
  · left
    by_contra hh
    have hj := joined_componentEdges_of_mem G hC (hc ha) (hc hpPos)
    have hcut := hj {a} ⟨mem_singleton_self _,fun h => hh (mem_singleton.mp h).symm⟩
    simp [he,cut] at hcut
  · obtain ⟨o⟩ := exists_component_order G hp hC he
    have bounds (x y z : V G) (hx : x ∈ C) (hy : y ∈ C) (hb : between x y z) :
        min (o.rank x) (o.rank y) ≤ o.rank z ∧ o.rank z ≤ max (o.rank x) (o.rank y) := by
      rcases hb with rfl | rfl | hb
      · exact ⟨min_le_left _ _,le_max_left _ _⟩
      · exact ⟨min_le_right _ _,le_max_right _ _⟩
      · exact (o.onPath_rank_between G hp.1 hC hx hy hb).2
    have hu' := bounds p q u (hc hpPos) (hc hq) (hLast u hu)
    have hv' := bounds p q v (hc hpPos) (hc hq) (hLast v hv)
    have ha' := bounds u v a (hc hu) (hc hv) (hFirst a ha)
    have hLow := (le_min hu'.1 hv'.1).trans ha'.1
    have hHigh := ha'.2.trans (max_le hu'.2 hv'.2)
    suffices h : ∀ x y : V G, x ∈ C → y ∈ C → o.rank x ≤ o.rank a → o.rank a ≤ o.rank y →
        between x y a by
      rcases le_total (o.rank p) (o.rank q) with ho | ho
      · exact h p q (hc hpPos) (hc hq) ((min_eq_left ho) ▸ hLow) ((max_eq_right ho) ▸ hHigh)
      · have h' := h q p (hc hq) (hc hpPos) ((min_eq_right ho) ▸ hLow) ((max_eq_left ho) ▸ hHigh)
        rcases h' with hp' | hq' | hp'
        · exact Or.inr (Or.inl hp')
        · exact Or.inl hq'
        · exact Or.inr (Or.inr (path_symm G P q p ▸ hp'))
    intro x y hx hy hl hr
    by_cases hxa : a = x
    · exact Or.inl hxa
    have hjoin := joined_mono G (fun _ h => ((mem_componentEdges G).mp h).1)
      (joined_componentEdges_of_mem G hC hx (hc ha))
    have hconn := (path_connected G hp.1 hjoin).1
    have hpos : 0 < G.degree (G.path P x a) a :=
      card_pos.mpr ((joined_symm G hconn) {a} ⟨mem_singleton_self _,by simp [Ne.symm hxa]⟩)
    obtain ⟨e,he,hend⟩ := incident_of_positive_degree G hpos
    obtain ⟨heC,hlo,hhi⟩ := (o.mem_path_iff x hx a (hc ha) hl e).mp he
    have hPath := (o.mem_path_iff x hx y hy (hl.trans hr) e).mpr ⟨heC,hlo,hhi.trans hr⟩
    exact Or.inr (Or.inr ⟨⟨e,hPath⟩,x,y,rfl,Or.inr (Or.inr ⟨e,hPath,hend⟩)⟩)

private lemma exists_extreme_positions {P : Edges G} (hp : G.paths P)
    {C A : Shore G} (hC : C ∈ G.components P) (hA : A ⊆ C) (hn : A.Nonempty) :
    ∃ u ∈ A, ∃ w ∈ A, ∀ a ∈ A, a = u ∨ a = w ∨ G.onPath P (G.path P u w) a := by
  classical
  rcases (G.componentEdges P C).eq_empty_or_nonempty with hz | hne
  · obtain ⟨u,hu⟩ := hn
    refine ⟨u,hu,u,hu,fun a ha => Or.inl ?_⟩
    have hj := joined_componentEdges_of_mem G hC (hA ha) (hA hu)
    by_contra he
    have hcut := hj {a} ⟨mem_singleton_self _,fun hm => he (mem_singleton.mp hm).symm⟩
    simp [hz,cut] at hcut
  · obtain ⟨o⟩ := exists_component_order G hp hC hne
    obtain ⟨u,hu,hlo⟩ := exists_min_image A o.rank hn
    obtain ⟨w,hw,hhi⟩ := exists_max_image A o.rank hn
    refine ⟨u,hu,w,hw,fun a ha => ?_⟩
    by_cases hau : a = u
    · exact Or.inl hau
    by_cases haw : a = w
    · exact Or.inr (Or.inl haw)
    have hle := (hlo a ha).trans (hhi a ha)
    have hjoin := joined_mono G (fun _ he => ((mem_componentEdges G).mp he).1)
      (joined_componentEdges_of_mem G hC (hA hu) (hA ha))
    have hconn := (path_connected G hp.1 hjoin).1
    have hpos : 0 < G.degree (G.path P u a) a :=
      card_pos.mpr ((joined_symm G hconn) {a} ⟨mem_singleton_self _,by simp [Ne.symm hau]⟩)
    obtain ⟨e,he,hend⟩ := incident_of_positive_degree G hpos
    obtain ⟨heC,hlo',hhi'⟩ := (o.mem_path_iff u (hA hu) a (hA ha) (hlo a ha) e).mp he
    have hePath := (o.mem_path_iff u (hA hu) w (hA hw) hle e).mpr ⟨heC,hlo',hhi'.trans (hhi a ha)⟩
    exact Or.inr (Or.inr ⟨⟨e,hePath⟩,u,w,rfl,Or.inr (Or.inr ⟨e,hePath,hend⟩)⟩)

lemma exists_extreme_links {P X : Edges G} (hp : G.paths P)
    {B : Groups G} (hB : G.block P X B) {C : Shore G} (hC : C ∈ B) :
    ∃ A ⊆ X, A.Nonempty ∧ A.card ≤ 2 ∧ G.extremes P X A C (B.erase C) ∧
      ∀ e ∈ A, ∃ D ∈ B.erase C, ∃ b : Bool,
        (G.arcEnds (e,b)).1 ∈ C ∧ (G.arcEnds (e,b)).2 ∈ D := by
  classical
  let positions := G.positions X C (B.erase C)
  have hpos : positions.Nonempty := by
    have hne : ({C} : Groups G) ≠ B := by
      have hc := hB.2.1.1
      intro he
      rw [← he,card_singleton] at hc
      omega
    obtain ⟨C',hC',D,hD,hCD⟩ := hB.2.1.2.1 {C} (singleton_subset_iff.mpr hC) (singleton_nonempty _) hne
    have hCC' := mem_singleton.mp hC'
    subst C'
    have hDC : D ∈ B.erase C := mem_erase.mpr ⟨by simpa using (mem_sdiff.mp hD).2,(mem_sdiff.mp hD).1⟩
    obtain ⟨_,e,he,b,h₁,h₂⟩ := hCD
    exact ⟨_,(mem_positions G).mpr ⟨h₁,e,he,b,rfl,mem_biUnion.mpr ⟨D,hDC,h₂⟩⟩⟩
  obtain ⟨u,hu,w,hw,hspan⟩ := exists_extreme_positions G hp (hB.1 hC)
    (fun a ha => ((mem_positions G).mp ha).1) hpos
  obtain ⟨huC,e,he,b,hue,huD⟩ := (mem_positions G).mp hu
  obtain ⟨hwC,f,hfX,d,hwf,hwD⟩ := (mem_positions G).mp hw
  let A : Edges G := {e,f}
  have heA : e ∈ A := mem_insert_self _ _
  have hfA : f ∈ A := mem_insert_of_mem (mem_singleton_self _)
  refine ⟨A,insert_subset he (singleton_subset_iff.mpr hfX),⟨e,heA⟩,?_,?_,?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  · exact ⟨u,(mem_positions G).mpr ⟨huC,e,heA,b,hue,huD⟩,
      w,(mem_positions G).mpr ⟨hwC,f,hfA,d,hwf,hwD⟩,hspan⟩
  · intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · obtain ⟨D,hD,hend⟩ := mem_biUnion.mp huD
      exact ⟨D,hD,b,hue.symm ▸ huC,hend⟩
    · obtain rfl := mem_singleton.mp hg
      obtain ⟨D,hD,hend⟩ := mem_biUnion.mp hwD
      exact ⟨D,hD,d,hwf.symm ▸ hwC,hend⟩

end WeightedECSS.Graph
