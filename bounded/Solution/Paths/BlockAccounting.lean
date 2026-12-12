module

public import Model
import Solution.Paths.SparseBlockCore
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Preimage

/-! A spanning forest of the quotient accounts for the vertices charged to each block. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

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

/-- The block sizes minus one sum to at most the number of quotient vertices. -/
theorem sum_block_sizes_le (P X : Edges G) :
    (∑ B ∈ (G.components P).powerset.filter (G.block P X), (B.card - 1)) ≤ (G.components P).card := by
  classical
  let C := G.components P
  let blocks := C.powerset.filter (G.block P X)
  let Q := (G.quotientGraph X).induce (↑C : Set (Shore G))
  obtain ⟨F,hF,hacyc,hreach⟩ := Q.exists_isAcyclic_reachable_eq_le
  let blockVertices (B : Groups G) : Finset C := univ.filter fun u => u.val ∈ B
  let blockEdges (B : Groups G) : Finset (Sym2 C) := F.edgeFinset.filter fun e => e.toFinset ⊆ blockVertices B
  have hbCard (B : Groups G) (hB : G.block P X B) : (blockVertices B).card = B.card := by
    have hImage : (blockVertices B).image Subtype.val = B := by
      ext a
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hv).2
      · intro ha
        exact mem_image.mpr ⟨⟨a,hB.1 ha⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    exact (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card hImage)
  have heCard (B : Groups G) (hB : G.block P X B) : (blockEdges B).card = B.card - 1 := by
    let V := blockVertices B
    have hV : V.Nonempty := card_pos.mp (by rw [show V.card = B.card from hbCard B hB]; have := hB.2.1.1; omega)
    let _ : Nonempty V := hV.to_subtype
    have htree : (F.induce (↑V : Set C)).IsTree := by
      refine ⟨⟨fun a b => ?_⟩,hacyc.induce _⟩
      have ha : a.val.val ∈ B := (mem_filter.mp a.property).2
      have hb : b.val.val ∈ B := (mem_filter.mp b.property).2
      obtain ⟨q,hq,hqB⟩ := exists_quotient_path G hB.2.1.2.1 ha hb
      have hqC (v : Shore G) (hv : v ∈ q.support) : v ∈ (↑C : Set (Shore G)) := hB.1 (hqB v hv)
      have hconn : Q.Reachable a.val b.val := ⟨q.induce (↑C : Set (Shore G)) hqC⟩
      have hr : F.Reachable a.val b.val := hreach.symm ▸ hconn
      obtain ⟨p,hp⟩ := hr.exists_isPath
      let incl : F →g G.quotientGraph X := ⟨Subtype.val,fun h => hF h⟩
      let w : (G.quotientGraph X).Walk a.val.val b.val.val := p.map incl
      have hwC (i : Shore G) (hi : i ∈ w.support) : i ∈ C := by
        rw [show w.support = p.support.map Subtype.val from SimpleGraph.Walk.support_map _ _] at hi
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        exact j.property
      have hpV (i : C) (hi : i ∈ p.support) : i ∈ (↑V : Set C) := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,block_path_stays G hB ha hb w (hp.map Subtype.val_injective) hwC _ ?_⟩
        rw [show w.support = p.support.map Subtype.val from SimpleGraph.Walk.support_map _ _]
        exact List.mem_map.mpr ⟨i,hi,rfl⟩
      exact ⟨p.induce (↑V : Set C) hpV⟩
    have htreeCard := htree.card_edgeFinset
    change (F.induce (↑V : Set C)).edgeFinset.card + 1 = Fintype.card V at htreeCard
    rw [Fintype.card_coe, show V.card = B.card from hbCard B hB] at htreeCard
    have heq : (blockEdges B).card + 1 = B.card :=
      (congrArg (· + 1) (F.card_filter_edgeFinset_toFinset_subset V)).trans htreeCard
    omega
  have hdisj : (blocks : Set (Groups G)).PairwiseDisjoint blockEdges := by
    intro B hB D hD hn
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨heF,heB⟩ := mem_filter.mp he
    have heD := (mem_filter.mp hf).2
    have hm : (↑e.toFinset : Set C).MapsTo Subtype.val (↑(B ∩ D) : Set (Shore G)) :=
      fun u hu => mem_inter.mpr ⟨(mem_filter.mp (heB hu)).2,(mem_filter.mp (heD hu)).2⟩
    have hcard := card_le_card_of_injOn Subtype.val hm Subtype.val_injective.injOn
    rw [Sym2.card_toFinset_of_not_isDiag e (F.not_isDiag_of_mem_edgeFinset heF)] at hcard
    exact hn (eq_of_block_inter_card G (mem_filter.mp (show B ∈ blocks from hB)).2
      (mem_filter.mp (show D ∈ blocks from hD)).2 hcard)
  change (∑ B ∈ blocks, (B.card - 1)) ≤ C.card
  calc
    _ = ∑ B ∈ blocks, (blockEdges B).card := sum_congr rfl fun B hB => (heCard B (mem_filter.mp hB).2).symm
    _ = (blocks.biUnion blockEdges).card := (card_biUnion hdisj).symm
    _ ≤ F.edgeFinset.card := card_le_card fun e he => by
      obtain ⟨B,_,h⟩ := mem_biUnion.mp he
      exact (mem_filter.mp h).1
    _ ≤ _ := by
      rcases isEmpty_or_nonempty C with he | hn
      · have h0 : F.edgeFinset = ∅ := Subsingleton.elim _ _
        simp [h0]
      · have hle := hacyc.ncard_edgeSet_add_one_le_card
        have hc : Nat.card C = C.card := (Fintype.card_eq_nat_card.symm).trans (Fintype.card_coe C)
        have he : F.edgeSet.ncard = F.edgeFinset.card :=
          (congrArg Set.ncard F.coe_edgeFinset.symm).trans (Set.ncard_coe_finset _)
        have hle' : F.edgeFinset.card + 1 ≤ C.card := by
          rw [← he, ← hc]
          exact hle
        exact (Nat.le_add_right _ 1).trans hle'

end BoundedWeights.Graph
