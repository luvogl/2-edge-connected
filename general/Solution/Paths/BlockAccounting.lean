module

public import Solution.Paths.BlockDefinitions
import Solution.Paths.SparseBlockCore
import Solution.Paths.ForestCharges
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Preimage

/-! A spanning forest of the quotient accounts for the vertices charged to each block. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

private lemma eq_of_block_inter_card {P X : Edges G} {B D : Groups G} (hB : G.block P X B)
    (hD : G.block P X D) (h : 2 ≤ (B ∩ D).card) : B = D := by
  have hc := qBlockCore_union G hB.2.1 hD.2.1 h
  have hs := union_subset hB.1 hD.1
  exact (hB.2.2 _ hs subset_union_left hc).trans (hD.2.2 _ hs subset_union_right hc).symm

private lemma block_path_stays {P X : Edges G} {B : Groups G} (hB : G.block P X B)
    {u v : Shore G} (hu : u ∈ B) (hv : v ∈ B) (p : (G.quotientGraph X).Walk u v)
    (hp : p.IsPath) (hpV : ∀ w ∈ p.support, w ∈ G.components P) :
    ∀ w ∈ p.support, w ∈ B := by
  classical
  intro w hw
  by_contra hn
  obtain ⟨Z,hZ,hwZ,hconn,hclosed⟩ := exists_closed_qConnected G (X := X)
    (show w ∈ G.components P \ B from mem_sdiff.mpr ⟨hpV w hw,hn⟩)
  obtain ⟨l,r,_,_,heq⟩ := (hp.mem_support_iff_exists_append).mp hw
  have hp' : (l.append r).IsPath := heq ▸ hp
  have hl (a : Shore G) (ha : a ∈ l.support) : a ∈ G.components P :=
    hpV a (heq.symm ▸ SimpleGraph.Walk.support_subset_support_append_left _ _ ha)
  have hr (a : Shore G) (ha : a ∈ r.support) : a ∈ G.components P :=
    hpV a (heq.symm ▸ SimpleGraph.Walk.support_subset_support_append_right _ _ ha)
  have touch (a : Shore G) (ha : a ∈ G.components P) (haZ : a ∉ Z)
      (z : Shore G) (hz : z ∈ Z) (h : G.adjacent X z a) : a ∈ B := by
    by_contra hb
    exact haZ (hclosed z hz a (mem_sdiff.mpr ⟨ha,hb⟩) h)
  have huZ : u ∉ Z := fun h => (mem_sdiff.mp (hZ h)).2 hu
  have hvZ : v ∉ Z := fun h => (mem_sdiff.mp (hZ h)).2 hv
  obtain ⟨z₁,hz₁,a,ha,hz₁Z,haZ,hza⟩ := qConnected_crossing G (qConnected_walk G l) Z
    ⟨w,List.mem_toFinset.mpr l.end_mem_support,hwZ⟩ ⟨u,List.mem_toFinset.mpr l.start_mem_support,huZ⟩
  obtain ⟨z₂,hz₂,b,hb,hz₂Z,hbZ,hzb⟩ := qConnected_crossing G (qConnected_walk G r) Z
    ⟨w,List.mem_toFinset.mpr r.start_mem_support,hwZ⟩ ⟨v,List.mem_toFinset.mpr r.end_mem_support,hvZ⟩
  have haB := touch a (hl a (List.mem_toFinset.mp ha)) haZ z₁ hz₁Z hza
  have hbB := touch b (hr b (List.mem_toFinset.mp hb)) hbZ z₂ hz₂Z hzb
  have hab : a ≠ b := hp'.ne_of_mem_support_of_append (fun h => hbZ (h.symm ▸ hwZ))
    (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
  have hdisj : Disjoint Z B := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hZ hz)).2
  obtain ⟨q,hq,hlen,hqB,hI⟩ := quotient_ear_of_attachments G hconn hdisj haB hbB hab hz₁Z hz₂Z
    (adjacent_symm G hza) hzb
  have hqV (c : Shore G) (hc : c ∈ q.support) : c ∈ G.components P :=
    (mem_union.mp (hqB c hc)).elim (fun h => hB.1 h) (fun h => (mem_sdiff.mp (hZ h)).1)
  obtain ⟨D,hDP,hBD,Y,hYX,_,hY,_⟩ :=
    extend_block_core_along_ear G hB.2.1 hB.1 Subset.rfl haB hbB hab q hq hlen hqV hI
  have hc : G.qBlockCore X D := ⟨hY.1,qConnected_mono G hYX hY.2.1,
    fun c hc => qConnected_mono G hYX (hY.2.2 c hc)⟩
  exact hBD.ne (hB.2.2 D hDP hBD.subset hc)

/-- Marked vertices can pay for all but one marked vertex in every block. -/
theorem sum_block_marked_sizes_le (P X : Edges G) (M : Groups G) (hM : M ⊆ G.components P) :
    (∑ B ∈ (G.components P).powerset.filter (G.block P X), ((B ∩ M).card - 1)) ≤ M.card := by
  classical
  let C := G.components P
  let blocks := C.powerset.filter (G.block P X)
  let Q := (G.quotientGraph X).induce (↑C : Set (Shore G))
  obtain ⟨F,hF,hacyc,hreach⟩ := Q.exists_isAcyclic_reachable_eq_le
  let vertices (B : Groups G) : Finset C := univ.filter fun u => u.val ∈ B
  have himage {B : Groups G} (hB : B ⊆ C) : (vertices B).image Subtype.val = B := by
    ext a
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hv).2
    · intro ha
      exact mem_image.mpr ⟨⟨a,hB ha⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hcard {B : Groups G} (hB : B ⊆ C) : (vertices B).card = B.card :=
    (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card (himage hB))
  have hinter (B D : Groups G) : vertices B ∩ vertices D = vertices (B ∩ D) := by
    ext u
    simp [vertices]
  have hpath (B : Groups G) (hB : B ∈ blocks) (a : C) (ha : a ∈ vertices B) (b : C) (hb : b ∈ vertices B) :
      ∃ p : F.Walk a b, p.IsPath ∧ ∀ w ∈ p.support, w ∈ vertices B := by
    have hb' := (mem_filter.mp hB).2
    have haB := (mem_filter.mp ha).2
    have hbB := (mem_filter.mp hb).2
    obtain ⟨q,_,hqB⟩ := exists_quotient_path G hb'.2.1.2.1 haB hbB
    have hqC (v : Shore G) (hv : v ∈ q.support) : v ∈ (↑C : Set (Shore G)) := hb'.1 (hqB v hv)
    have hconn : Q.Reachable a b := ⟨q.induce (↑C : Set (Shore G)) hqC⟩
    have hr : F.Reachable a b := hreach.symm ▸ hconn
    obtain ⟨p,hp⟩ := hr.exists_isPath
    let incl : F →g G.quotientGraph X := ⟨Subtype.val, fun h => hF h⟩
    let w : (G.quotientGraph X).Walk a.val b.val := p.map incl
    have hs : w.support = p.support.map Subtype.val := SimpleGraph.Walk.support_map _ _
    have hwC (i : Shore G) (hi : i ∈ w.support) : i ∈ C := by
      rw [hs] at hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact j.property
    refine ⟨p,hp,fun j hj => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact block_path_stays G hb' haB hbB w (hp.map Subtype.val_injective) hwC _
      (hs.symm ▸ List.mem_map.mpr ⟨j,hj,rfl⟩)
  have hcross (B : Groups G) (hB : B ∈ blocks) (D : Groups G) (hD : D ∈ blocks) (hne : B ≠ D) :
      (vertices B ∩ vertices D).card ≤ 1 := by
    have hb' := (mem_filter.mp hB).2
    have hd' := (mem_filter.mp hD).2
    rw [hinter,hcard (inter_subset_left.trans hb'.1)]
    by_contra! h
    exact hne (eq_of_block_inter_card G hb' hd' h)
  have h := sum_subtree_marked_card_sub_one_le F hacyc blocks univ (vertices M) vertices
    (subset_univ _) (fun _ _ => subset_univ _) hpath hcross
  rw [hcard hM] at h
  have heq (B : Groups G) (_hB : B ∈ blocks) : (vertices B ∩ vertices M).card - 1 = (B ∩ M).card - 1 := by
    rw [hinter,hcard (inter_subset_right.trans hM)]
  simpa only [sum_congr rfl heq] using h

/-- The block sizes minus one sum to at most the number of quotient vertices. -/
theorem sum_block_sizes_le (P X : Edges G) :
    (∑ B ∈ (G.components P).powerset.filter (G.block P X), (B.card - 1)) ≤ (G.components P).card := by
  have h := sum_block_marked_sizes_le G P X (G.components P) Subset.rfl
  have heq (B : Groups G) (hB : B ∈ (G.components P).powerset.filter (G.block P X)) :
      (B ∩ G.components P).card - 1 = B.card - 1 := by
    rw [inter_eq_left.mpr ((mem_filter.mp hB).2).1]
  rwa [sum_congr rfl heq] at h

end WeightedECSS.Graph
