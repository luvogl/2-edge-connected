module

public import Model
public import Solution.Graph.Branching
public import Solution.ThinSets.DependencyCovers
import Solution.Graph.AncestorPaths
import Solution.ThinSets.DependencyOverlap

/-! Shadows sharing a vertex in a retained component are comparable in the dependency forest. -/

public section
noncomputable section
open Relation
open Finset
set_option autoImplicit false

namespace BoundedWeights.DependencyCovers

open Graph
variable {G : Graph} {T : Edges G} {r : V G} {U W : Finset (Edges G)} (D : DependencyCovers G T r U W)

@[expose] def branching (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop) :
    Branching (Edges G) where
  arc := fun P Q => ∃ u, D.arc u P Q ∧ keep u
  rank := fun P => G.rootDepth T r (D.apex P)
  rank_lt := fun ⟨_,h,_⟩ => h.2.2.2.1
  unique_parent := fun ⟨_,h,_⟩ ⟨_,h',_⟩ => (arc_unique_parent D hT hU h h').2

lemma apex_subset_of_reaches (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop) {P Q : Edges G}
    (h : ReflTransGen (D.branching hT hU keep).arc P Q) :
    G.path T r (D.apex P) ⊆ G.path T r (D.apex Q) := by
  induction h with
  | refl => exact Subset.rfl
  | tail _ h ih =>
    obtain ⟨_,h,_⟩ := h
    exact ih.trans (arc_private_edge D hT h).1

private lemma overlap_gives_reach (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop)
    {P Q : Edges G} (hP : P ∈ W) (hQ : Q ∈ W) {w : V G}
    (hPw : G.onPath T P w) (hQw : G.onPath T Q w)
    (hdepth : G.rootDepth T r (D.apex P) ≤ G.rootDepth T r (D.apex Q))
    (hroot : (D.branching hT hU keep).root P = (D.branching hT hU keep).root Q) :
    ReflTransGen (D.branching hT hU keep).arc P Q := by
  classical
  let B := D.branching hT hU keep
  have hrP := B.root_reaches P
  have hrQ := B.root_reaches Q
  by_contra hn
  have hnroot : B.root P ≠ P := fun he => hn ((hroot.symm.trans he) ▸ hrQ)
  have hrank := B.reaches_rank_lt hrP hnroot
  have hrank' : B.rank (B.root Q) < B.rank P := by
    have he : B.root P = B.root Q := hroot
    rwa [← he]
  obtain ⟨X,Y,_,hXY,hYQ,hXP,hPY⟩ := B.arc_crossing_rank hrQ (B.rank P) hrank' hdepth
  have hne : P ≠ Y := fun he => hn (he.symm ▸ hYQ)
  obtain ⟨u,hArc,_⟩ := hXY
  have hPar : ∃ v S, D.arc v S P := by
    rcases hrP.cases_tail with h | ⟨S,_,v,hlast,_⟩
    · exact (hnroot h.symm).elim
    · exact ⟨v,S,hlast⟩
  obtain ⟨v,S,hSP⟩ := hPar
  obtain ⟨a,b,heq,hApex⟩ := D.apex_spec P hP
  obtain ⟨c,d,heq',hApex'⟩ := D.apex_spec Q hQ
  have hnP : (G.path T a b).Nonempty := heq ▸ hPw.1
  have hnQ : (G.path T c d).Nonempty := heq' ▸ hQw.1
  have hPw' := (onPath_iff_lca_ancestor G hT r a b (D.apex P) w hnP hApex).mp (heq ▸ hPw)
  have hQw' := (onPath_iff_lca_ancestor G hT r c d (D.apex Q) w hnQ hApex').mp (heq' ▸ hQw)
  have hYQ' := apex_subset_of_reaches D hT hU keep hYQ
  have hYw := hYQ'.trans hQw'.1
  have hPY' := root_subset_of_depth_le G hT r _ _ w hPw'.1 hYw hPY
  have hInside : G.onPath T P (D.apex Y) := heq.symm ▸
    (onPath_iff_lca_ancestor G hT r a b (D.apex P) (D.apex Y) hnP hApex).mpr
      ⟨hPY',hPw'.2.elim (fun h => Or.inl (hYw.trans h)) (fun h => Or.inr (hYw.trans h))⟩
  exact arc_cannot_skip_overlapping_apex D hT hU hArc hSP hne hXP hPY hInside

theorem overlap_comparable (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop) {P Q : Edges G}
    (hP : P ∈ W) (hQ : Q ∈ W) {w : V G} (hPw : G.onPath T P w) (hQw : G.onPath T Q w)
    (hroot : (D.branching hT hU keep).root P = (D.branching hT hU keep).root Q) :
    ReflTransGen (D.branching hT hU keep).arc P Q ∨ ReflTransGen (D.branching hT hU keep).arc Q P := by
  rcases le_total (G.rootDepth T r (D.apex P)) (G.rootDepth T r (D.apex Q)) with h | h
  · exact Or.inl (overlap_gives_reach D hT hU keep hP hQ hPw hQw h hroot)
  · exact Or.inr (overlap_gives_reach D hT hU keep hQ hP hQw hPw h hroot.symm)

theorem cover_reaches_of_apex_le (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop)
    {u : Edges G} (hu : u ∈ U) (hkeep : keep u) {P Q : Edges G} (hP : P ∈ D.cover u)
    (hQ : Q ∈ D.cover u) (hle : G.rootDepth T r (D.apex P) ≤ G.rootDepth T r (D.apex Q)) :
    ReflTransGen (D.branching hT hU keep).arc P Q := by
  classical
  let depth (A : Edges G) := G.rootDepth T r (D.apex A)
  induction Q using (measure depth).wf.induction with
  | h Q ih =>
    rcases hle.eq_or_lt with heq | hlt
    · exact (apex_depth_injective D hT hu hP hQ heq) ▸ ReflTransGen.refl
    · let before := (D.cover u).filter (fun R => depth R < depth Q)
      have hn : before.Nonempty := ⟨P,mem_filter.mpr ⟨hP,hlt⟩⟩
      obtain ⟨R,hR,hmax⟩ := exists_max_image before depth hn
      obtain ⟨hR,hRlt⟩ := mem_filter.mp hR
      have hPR : depth P ≤ depth R := hmax P (mem_filter.mpr ⟨hP,hlt⟩)
      have hArc : D.arc u R Q := ⟨hu,hR,hQ,hRlt,fun X hX hx =>
        not_lt_of_ge (hmax X (mem_filter.mpr ⟨hX,hx.2⟩)) hx.1⟩
      exact (ih R hRlt hR hPR).tail ⟨u,hArc,hkeep⟩

lemma cover_has_one_root (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop)
    {u : Edges G} (hu : u ∈ U) (hkeep : keep u) {P Q : Edges G} (hP : P ∈ D.cover u) (hQ : Q ∈ D.cover u) :
    (D.branching hT hU keep).root P = (D.branching hT hU keep).root Q := by
  let B := D.branching hT hU keep
  rcases le_total (B.rank P) (B.rank Q) with h | h
  · exact B.root_eq_of_reaches (cover_reaches_of_apex_le D hT hU keep hu hkeep hP hQ h)
  · exact (B.root_eq_of_reaches (cover_reaches_of_apex_le D hT hU keep hu hkeep hQ hP h)).symm

def componentFamily (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop) :
    Finset (Finset (Edges G)) := by
  classical
  let B := D.branching hT hU keep
  exact (W.image B.root).image (fun p => W.filter (fun P => B.root P = p))

lemma mem_componentFamily (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop)
    {C : Finset (Edges G)} :
    C ∈ D.componentFamily hT hU keep ↔
      ∃ P ∈ W, C = W.filter (fun Q => (D.branching hT hU keep).root Q = (D.branching hT hU keep).root P) := by
  classical
  simp only [componentFamily,mem_image]
  constructor
  · rintro ⟨p,⟨P,hP,rfl⟩,rfl⟩
    exact ⟨P,hP,rfl⟩
  · rintro ⟨P,hP,rfl⟩
    exact ⟨_,⟨P,hP,rfl⟩,rfl⟩

theorem components_partition_and_cover (hT : G.tree T) (hU : G.reference T r U) (keep : Edges G → Prop) :
    let parts := D.componentFamily hT hU keep
    parts.biUnion id = W ∧ (∀ C ∈ parts, C.Nonempty) ∧
      (∀ C ∈ parts, ∀ E ∈ parts, C ≠ E → Disjoint C E) ∧
      ∀ u ∈ U, keep u → u ∈ parts.biUnion (G.drop U) := by
  classical
  let B := D.branching hT hU keep
  let parts := D.componentFamily hT hU keep
  have hpart {C : Finset (Edges G)} (hC : C ∈ parts) : ∃ P ∈ W, C = W.filter (fun Q => B.root Q = B.root P) :=
    (mem_componentFamily D hT hU keep).mp hC
  have hmem {P : Edges G} (hP : P ∈ W) : W.filter (fun Q => B.root Q = B.root P) ∈ parts :=
    (mem_componentFamily D hT hU keep).mpr ⟨P,hP,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · ext P
    constructor
    · intro h
      obtain ⟨C,hC,hP⟩ := mem_biUnion.mp h
      obtain ⟨Q,_,rfl⟩ := hpart hC
      exact (mem_filter.mp hP).1
    · intro hP
      exact mem_biUnion.mpr ⟨_,hmem hP,mem_filter.mpr ⟨hP,rfl⟩⟩
  · intro C hC
    obtain ⟨P,hP,rfl⟩ := hpart hC
    exact ⟨P,mem_filter.mpr ⟨hP,rfl⟩⟩
  · intro C hC E hE hne
    obtain ⟨P,_,rfl⟩ := hpart hC
    obtain ⟨Q,_,rfl⟩ := hpart hE
    refine disjoint_left.mpr fun Z hZ hZ' => hne ?_
    have he := (mem_filter.mp hZ).2.symm.trans (mem_filter.mp hZ').2
    exact congrArg (fun z => W.filter (fun Q => B.root Q = z)) he
  · intro u hu hkeep
    obtain ⟨e,he⟩ := (hU.2.1 u hu).1.1
    obtain ⟨P,hP,_⟩ := mem_biUnion.mp (D.cover_path u hu he)
    let C := W.filter (fun Q => B.root Q = B.root P)
    have hCov : D.cover u ⊆ C := fun Q hQ => mem_filter.mpr
      ⟨D.cover_subset u hu hQ,cover_has_one_root D hT hU keep hu hkeep hQ hP⟩
    have hSub : u ⊆ C.biUnion id := (D.cover_path u hu).trans (biUnion_subset_biUnion_of_subset_left id hCov)
    exact mem_biUnion.mpr ⟨C,hmem (D.cover_subset u hu hP),mem_filter.mpr ⟨hu,hSub⟩⟩

end BoundedWeights.DependencyCovers
