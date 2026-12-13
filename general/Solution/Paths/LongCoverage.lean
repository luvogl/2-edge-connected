module

public import Solution.Paths.LongIntervals
public import Solution.Graph.RouteCycles
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Machines.MaskCover
import Mathlib.Tactic

/-! A minimal interval cover supplies the ordinary purchase and covers all original routes. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def retainedLongLabels (F J X : Edges G) (r : V G) (expanded : Bool) : Edges G :=
  minimalMaskCover (intervalMask G.longWidth (G.longLeft F J r expanded) (G.longRight F J r expanded)) X

theorem retainedLongLabels_spec (F J X : Edges G) (r : V G) (expanded : Bool) :
    let Y := G.retainedLongLabels F J X r expanded
    let L := G.longLeft F J r expanded
    let U := G.longRight F J r expanded
    Y ⊆ X ∧ intervalUnion L U Y = intervalUnion L U X ∧ minimalIntervals L U Y := by
  let L := G.longLeft F J r expanded
  let U := G.longRight F J r expanded
  let Y := G.retainedLongLabels F J X r expanded
  let ls := List.finRange G.m
  have hy : Y = ls.foldl (intervalPrune L U) X :=
    minimalMaskCover_interval L U (G.longRight_lt_width F J r expanded) X
  have h := intervalCover_fold_spec L U X ls
  change (ls.foldl (intervalPrune L U) X) ⊆ X ∧
    intervalUnion L U (ls.foldl (intervalPrune L U) X) = intervalUnion L U X ∧
    (∀ e ∈ ls, e ∈ ls.foldl (intervalPrune L U) X →
      ¬ interval L U e ⊆ intervalUnion L U ((ls.foldl (intervalPrune L U) X).erase e)) at h
  rw [← hy] at h
  exact ⟨h.1,h.2.1,fun e he => h.2.2 e (List.mem_finRange e) he⟩

theorem long_not_tree {F J : Edges G} (hT : G.tree (F ∪ J)) {e : E G}
    (he : 2 ≤ (G.route (F ∪ J) e ∩ J).card) : e ∉ F ∪ J := by
  intro hf
  have hsub : (G.route (F ∪ J) e ∩ J) ⊆ {e} := by
    rw [route,G.path_of_edge hT.1 hf]
    exact inter_subset_left
  have h := card_le_card hsub
  simp only [card_singleton] at h
  omega

theorem retainedLongLabels_card {F J X : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (expanded : Bool) (hx : ∀ e ∈ X, 2 ≤ (G.route (F ∪ J) e ∩ J).card)
    (ht : expanded = true → ∀ e ∈ X, G.localTerminals F e) :
    (G.retainedLongLabels F J X r expanded).card ≤ J.card := by
  let Y := G.retainedLongLabels F J X r expanded
  let p := G.longPosition F J r expanded
  let lo := G.longLeft F J r expanded
  let hi := G.longRight F J r expanded
  have hs := G.retainedLongLabels_spec F J X r expanded
  have h := G.longPosition_injOn_connectors hT hO expanded
  have hc := hs.2.2.card_le_hits (J.image p) (by
    intro e he
    let A := G.route (F ∪ J) e ∩ J
    have hb : (↑A : Set (E G)).MapsTo p (↑((J.image p).filter fun k => k ∈ interval lo hi e) : Set ℕ) := by
      intro f hf
      obtain ⟨hr,hj⟩ := mem_inter.mp hf
      exact mem_filter.mpr ⟨mem_image_of_mem _ hj,
        (G.route_iff_longPosition hT hO hd expanded (fun h => ht h e (hs.1 he)) (mem_union_right F hj)).mp hr⟩
    have heq := card_le_card_of_injOn p hb (h.mono (by intro f hf; exact (mem_inter.mp hf).2))
    exact (hx e (hs.1 he)).trans heq)
  rw [card_image_of_injOn h] at hc
  exact hc

theorem retainedLongLabels_cover {F J X : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (expanded : Bool) (ht : expanded = true → ∀ e ∈ X, G.localTerminals F e)
    {e f : E G} (he : e ∈ X) (hf : f ∈ G.route (F ∪ J) e) :
    ∃ a ∈ G.retainedLongLabels F J X r expanded, f ∈ G.route (F ∪ J) a := by
  let Y := G.retainedLongLabels F J X r expanded
  let p := G.longPosition F J r expanded
  let lo := G.longLeft F J r expanded
  let hi := G.longRight F J r expanded
  have hs := G.retainedLongLabels_spec F J X r expanded
  have hb : f ∈ F ∪ J := G.path_subset _ _ _ hf
  have hmem : p f ∈ intervalUnion lo hi X := mem_biUnion.mpr ⟨e,he,
    (G.route_iff_longPosition hT hO hd expanded (fun h => ht h e he) hb).mp hf⟩
  have heq : intervalUnion lo hi Y = intervalUnion lo hi X := hs.2.1
  obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp (heq.symm ▸ hmem)
  exact ⟨a,ha,(G.route_iff_longPosition hT hO hd expanded (fun h => ht h a (hs.1 ha)) hb).mpr ha'⟩

theorem ordinary_long_bound {F J X : Edges G} {r : V G} (hT : G.tree (F ∪ J)) (hO : G.ChainOrder (F ∪ J) r)
    (hd : Disjoint F J) (hx : ∀ e ∈ X, 2 ≤ (G.route (F ∪ J) e ∩ J).card) :
    let H := J ∪ G.retainedLongLabels F J X r false
    H ⊆ J ∪ X ∧ J ⊆ H ∧ H.card ≤ 2*((G.components F).card-1) ∧
      ∀ e ∈ X, G.protectedLabel (F ∪ H) e := by
  let Y := G.retainedLongLabels F J X r false
  let H := J ∪ Y
  have hy := (G.retainedLongLabels_spec F J X r false).1
  have hfalse : false = true → ∀ e ∈ X, G.localTerminals F e := fun h => (Bool.false_ne_true h).elim
  have hc : Y.card ≤ J.card := G.retainedLongLabels_card hT hO hd false hx hfalse
  have hn := G.connectorCount hT hd r.pos
  refine ⟨union_subset_union Subset.rfl hy,subset_union_left,?_,?_⟩
  · have hh : H.card ≤ J.card + Y.card := card_union_le _ _
    change H.card ≤ _
    omega
  · intro e he
    apply G.protected_of_route_covered hT
    intro f hf
    obtain ⟨a,ha,hroute⟩ := G.retainedLongLabels_cover hT hO hd false hfalse he hf
    have hsub : G.routeCycle (F ∪ J) a ⊆ F ∪ H := by
      apply insert_subset (mem_union_right F (mem_union_right J ha))
      exact (G.path_subset _ _ _).trans (union_subset_union Subset.rfl subset_union_left)
    exact G.robust_mono hsub (G.routeCycle_protected hT (G.long_not_tree hT (hx a (hy ha))) (mem_insert_of_mem hroute))

end WeightedECSS.Graph
