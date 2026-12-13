module

public import Solution.Paths.BlockDefinitions
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Solution.Paths.NeighborGroups
import Solution.Paths.QuotientBlocks

/-! A cut witnessing that a path edge is a bridge also cuts only that edge before retention. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph
variable (G : Graph)

private lemma joined_of_component_members {P : Edges G} {C : Shore G} (hC : C ∈ G.components P)
    {u w : V G} (hu : u ∈ C) (hw : w ∈ C) : G.joined P u w :=
  joined_mono G (fun _ he => ((mem_componentEdges G).mp he).1) (joined_componentEdges_of_mem G hC hu hw)

private lemma same_side_of_uncut_component {P : Edges G} {S : Shore G} {f : E G} (hf : G.cut P S = {f})
    {C : Shore G} (hC : C ∈ G.components P) (hCf : C ≠ G.component P (G.ends f).1)
    {u w : V G} (hu : u ∈ C) (hw : w ∈ C) : u ∈ S ↔ w ∈ S := by
  have he : G.cut (G.componentEdges P C) S = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    have hsub : G.componentEdges P C ⊆ P := fun _ h => ((mem_componentEdges G).mp h).1
    have hef : e = f := mem_singleton.mp (hf ▸ cut_mono G hsub S he)
    subst e
    exact hCf (component_eq_of_mem G hC
      ((mem_componentEdges G).mp ((mem_cut_iff G _ _ _).mp he).1).2).symm
  exact (joined_iff G _ _ _).mp (joined_componentEdges_of_mem G hC hu hw) S he

section Preservation

variable (P X Y : Edges G) (hp : G.paths P) (hx : X ⊆ G.exterior P) (hy : G.retained P X Y)
include hp hx hy

/-- cl:path-edges -/
theorem path_bridges (f : E G) (hf : f ∈ P) : G.bridge (P ∪ Y) f ↔ G.bridge (P ∪ X) f := by
  classical
  refine ⟨?_,fun h => ⟨mem_union_left _ hf, fun hj => h.2
    (joined_mono G (fun a ha => mem_erase.mpr ⟨(mem_erase.mp ha).1,
      (union_subset_union (Subset.rfl : P ⊆ P) hy.1 (mem_erase.mp ha).2)⟩) hj)⟩⟩
  intro hb
  obtain ⟨S,hS,hcut⟩ := bridge_cut G hb
  let v := G.component P (G.ends f).1
  have hv : v ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
  have hfX : f ∉ X := fun h =>
    (mem_filter.mp (hx h)).2 (joined_of_mem G hf)
  have hYS : G.cut Y S = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => by
    have : e = f := mem_singleton.mp (hcut ▸ cut_mono G subset_union_right S he)
    exact hfX (this ▸ hy.1 ((mem_cut_iff G _ _ _).mp he).1)
  have hPS : G.cut P S = {f} := by
    have h := hcut
    rw [cut_union,hYS,union_empty] at h
    exact h
  let K := (G.components P).filter (fun C => ∃ u ∈ C, u ∈ S)
  have hside {C : Shore G} (hC : C ∈ (G.components P).erase v) {u : V G} (hu : u ∈ C) : u ∈ S ↔ C ∈ K := by
    obtain ⟨hne,hCP⟩ := mem_erase.mp hC
    constructor
    · exact fun huS => mem_filter.mpr ⟨hCP,u,hu,huS⟩
    · intro hCK
      obtain ⟨_,w,hw,hwS⟩ := mem_filter.mp hCK
      exact (same_side_of_uncut_component G hPS hCP hne hu hw).mpr hwS
  have hYside {C D : Shore G} (hC : C ∈ (G.components P).erase v) (hD : D ∈ (G.components P).erase v)
      (hadj : G.adjacent Y C D) : C ∈ K ↔ D ∈ K := by
    obtain ⟨_,e,he,b,hnear,hfar⟩ := hadj
    have hh := (cut_eq_empty_iff G _ _).mp hYS e he
    have hArc : (G.arcEnds (e,b)).1 ∈ S ↔ (G.arcEnds (e,b)).2 ∈ S := by
      cases b
      · simpa [arcEnds] using hh
      · simpa [arcEnds] using hh.symm
    exact ((hside hC hnear).symm.trans hArc).trans (hside hD hfar)
  have hZside {Z : Groups G} (hZ : Z ⊆ (G.components P).erase v) (hConn : G.qConnected Y Z)
      {C D : Shore G} (hC : C ∈ Z) (hD : D ∈ Z) : C ∈ K ↔ D ∈ K := by
    have hh (a b : Shore G) (ha : a ∈ Z) (hb : b ∈ Z) (haK : a ∈ K) : b ∈ K := by
      by_contra hn
      obtain ⟨c,hc,d,hd,hcK,hdK,hcd⟩ := qConnected_crossing G hConn K ⟨a,ha,haK⟩ ⟨b,hb,hn⟩
      exact hdK ((hYside (hZ hc) (hZ hd) hcd).mp hcK)
    exact ⟨hh C D hC hD,hh D C hD hC⟩
  have hnear {e : E G} {b : Bool} (he : e ∈ X) (hhead : (G.arcEnds (e,b)).1 ∈ v)
      {D : Shore G} (hD : D ∈ (G.components P).erase v) (hfar : (G.arcEnds (e,b)).2 ∈ D) :
      (G.arcEnds (e,b)).1 ∈ S ↔ (G.arcEnds (e,b)).2 ∈ S := by
    obtain ⟨Z,hZ,hDZ,hConn,hClosed⟩ := exists_closed_qConnected G (X := X) hD
    have hAdj : G.adjacent X v D := ⟨Ne.symm (mem_erase.mp hD).1,e,he,b,hhead,hfar⟩
    have hGroup : G.neighborGroup P X v Z := ⟨hZ,hConn,⟨D,hDZ,hAdj⟩,hClosed⟩
    obtain ⟨_,hYConn,hExt⟩ := neighbor_groups G P X Y hp hx hy v hv Z hGroup
    obtain ⟨a,ha,c,hc,hBetween⟩ := hExt
    have hpos (u : V G) (hu : u ∈ G.positions Y v Z) : u ∈ v ∧ (u ∈ S ↔ D ∈ K) := by
      obtain ⟨_,huv,g,hg,d,heq,hfar'⟩ := mem_filter.mp hu
      obtain ⟨C,hCZ,hCfar⟩ := mem_biUnion.mp hfar'
      have hG := (cut_eq_empty_iff G _ _).mp hYS g hg
      have hArc : (G.arcEnds (g,d)).1 ∈ S ↔ (G.arcEnds (g,d)).2 ∈ S := by
        cases d
        · simpa [arcEnds] using hG
        · simpa [arcEnds] using hG.symm
      exact ⟨huv,heq ▸ (hArc.trans ((hside (hZ hCZ) hCfar).trans (hZside hZ hYConn hCZ hDZ)))⟩
    have ⟨hav,haS⟩ := hpos a ha
    have ⟨hcv,hcS⟩ := hpos c hc
    have hA : (G.arcEnds (e,b)).1 ∈ G.positions X v Z :=
      mem_filter.mpr ⟨mem_univ _,hhead,e,he,b,rfl,mem_biUnion.mpr ⟨D,hDZ,hfar⟩⟩
    have hpac := joined_of_component_members G hv hav hcv
    have hj := (joined_erase_iff_of_singleton_cut G hPS hpac).mpr (haS.trans hcS.symm)
    have hmem : (G.arcEnds (e,b)).1 ∈ S ↔ D ∈ K := by
      rcases hBetween _ hA with h | h | h
      · exact h.symm ▸ haS
      · exact h.symm ▸ hcS
      · have hsub := path_subset_of_joined G (erase_subset f P) hj
        have hw := joined_mono G hsub (onPath_joined G hp.1 hpac h)
        have hempty : G.cut (P.erase f) S = ∅ := by rw [cut_erase,hPS]; simp
        exact (((joined_iff G _ _ _).mp hw S hempty).symm).trans haS
    exact hmem.trans (hside hD hfar).symm
  have hXS : G.cut X S = ∅ := by
    rw [cut_eq_empty_iff]
    intro e he
    let a := (G.ends e).1
    let b := (G.ends e).2
    let C := G.component P a
    let D := G.component P b
    have haC : a ∈ C := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hbD : b ∈ D := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hC : C ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have hD : D ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have hCD : C ≠ D := fun h => (mem_filter.mp (hx he)).2 ((component_eq_iff G _ _ _).mp h)
    by_cases hCv : C = v
    · have hDv : D ≠ v := fun h => hCD (hCv.trans h.symm)
      exact hnear (b := false) he (hCv ▸ haC) (mem_erase.mpr ⟨hDv,hD⟩) hbD
    by_cases hDv : D = v
    · exact (hnear (b := true) he (hDv ▸ hbD) (mem_erase.mpr ⟨hCv,hC⟩) haC).symm
    have hC' : C ∈ (G.components P).erase v := mem_erase.mpr ⟨hCv,hC⟩
    have hD' : D ∈ (G.components P).erase v := mem_erase.mpr ⟨hDv,hD⟩
    obtain ⟨Z,hZ,hCZ,hConn,hClosed⟩ := exists_closed_qConnected G (X := X) hC'
    have hDZ := hClosed C hCZ D hD' ⟨hCD,e,he,false,haC,hbD⟩
    have hYY := retained_connected_without G hy hZ hConn hClosed
    exact (hside hC' haC).trans ((hZside hZ hYY hCZ hDZ).trans (hside hD' hbD).symm)
  have hc : G.cut (P ∪ X) S = {f} := by rw [cut_union,hPS,hXS,union_empty]
  refine ⟨mem_union_left _ hf,fun hj => ?_⟩
  have he : G.cut ((P ∪ X).erase f) S = ∅ := by rw [cut_erase,hc]; simp
  exact hS.2 (((joined_iff G _ _ _).mp hj S he).mp hS.1)

end Preservation

end WeightedECSS
