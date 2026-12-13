module

public import Solution.Optimization.BidirectedEncoding
public import Solution.Graph.ForestScan
public import Solution.Graph.RootedIntervals
public import Solution.Flow.EnteringArcs
import Solution.Graph.RootedTreeEdges
import Solution.Graph.Connectivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Use a rooted cut optimum to find a minimum-weight spanning tree extending a free forest. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def spanningNetwork (S : Edges G) (w : E G → ℚ) (r : V G) : RootedPurchaseNetwork :=
  { G.bidirectedPurchase r S univ with
    demand := 1
    price := fun i => w (G.bidirectedArc i).1 }

@[expose] def orientedEdges (T : Edges G) (r : V G) : Arcs G :=
  T.image fun e => (e,decide (¬ G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2))

private lemma oriented_endpoints (T : Edges G) (r : V G) (e : E G) :
    G.arcEnds (e,decide (¬ G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2)) = G.rootEnds T r e := by
  by_cases h : G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2 <;>
    simp [arcEnds,rootEnds,h,Prod.swap]

lemma oriented_edge_rooted {T : Edges G} (hT : G.tree T) (r : V G) {U : Shore G} (hU : U.Nonempty) (hr : r ∉ U) :
    (enteringArcs G (G.orientedEdges T r) U).Nonempty := by
  let ranks := U.image (G.rootDepth T r)
  have hRanks : ranks.Nonempty := hU.image _
  obtain ⟨v,hv,hmin⟩ := mem_image.mp (min'_mem ranks hRanks)
  have hvr : r ≠ v := fun h => hr (h.symm ▸ hv)
  obtain ⟨e,he,hv'⟩ := G.rootEnds_child_exists hT r v hvr
  have hOutside : (G.rootEnds T r e).1 ∉ U := by
    intro hp
    have hle := min'_le ranks _ (mem_image_of_mem _ hp)
    rw [← hmin,← hv'] at hle
    have h := (G.rootEnds_order hT r he).2.2.1
    omega
  refine ⟨(e,decide (¬ G.rootDepth T r (G.ends e).1 < G.rootDepth T r (G.ends e).2)),?_⟩
  apply (mem_enteringArcs G _ _ _).mpr
  rw [G.oriented_endpoints T r e]
  exact ⟨mem_image_of_mem _ he,hOutside,hv'.symm ▸ hv⟩

@[expose] def spanningPoint (T : Edges G) (r : V G) : Fin (G.m+G.m) → ℚ :=
  fun i => if G.bidirectedArc i ∈ G.orientedEdges T r then 1 else 0

lemma spanningPoint_feasible {S T : Edges G} (hT : G.tree T) (hTS : T ⊆ S) (w : E G → ℚ) (r : V G) :
    (G.spanningNetwork S w r).feasible (G.spanningPoint T r) := by
  constructor
  · intro i
    by_cases hi : G.bidirectedArc i ∈ G.orientedEdges T r
    · obtain ⟨e,he,hEq⟩ := mem_image.mp (show _ ∈ T.image _ from hi)
      have hS : (G.bidirectedArc i).1 ∈ S := (congrArg Prod.fst hEq) ▸ hTS he
      simp only [spanningPoint,hi,ite_true,spanningNetwork,bidirectedPurchase,hS,decide_true,zero_le_one,le_rfl,and_self]
    · simp only [spanningPoint,hi,ite_false,le_rfl,true_and]
      split <;> norm_num
  · intro U hU hr
    have hCut := directedCutValue_incidence G (G.orientedEdges T r) U
    have he : directedCutValue (G.spanningNetwork S w r).tail (G.spanningNetwork S w r).head
        (G.spanningPoint T r) U = (enteringArcs G (G.orientedEdges T r) U).card := by
      rw [← hCut]
      unfold directedCutValue
      exact Fintype.sum_equiv G.bidirectedArc _ _ (fun _ => rfl)
    rw [he]
    change (1:ℚ) ≤ _
    exact_mod_cast card_pos.mpr (G.oriented_edge_rooted hT r hU hr)

lemma spanningPoint_cost (S T : Edges G) (w : E G → ℚ) (r : V G) :
    (∑ i, (G.spanningNetwork S w r).price i * G.spanningPoint T r i) = ∑ e ∈ T, w e := by
  have hSum : (∑ i, (G.spanningNetwork S w r).price i * G.spanningPoint T r i) =
      ∑ a : Arc G, w a.1 * (if a ∈ G.orientedEdges T r then 1 else 0) :=
    Fintype.sum_equiv G.bidirectedArc _ _ fun _ => rfl
  rw [hSum]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  rw [show univ.filter (fun a => a ∈ G.orientedEdges T r) = G.orientedEdges T r from by simp,orientedEdges]
  exact sum_image (fun i _ j _ he => congrArg (fun a : Arc G => a.1) he)

@[expose] def spanningArcs (p : Fin (G.m+G.m) → ℚ) : Arcs G :=
  univ.filter fun a => 0 < p (G.bidirectedArc.symm a)

private lemma spanningArcs_connected {A : Arcs G} (r : V G)
    (hA : ∀ U : Shore G, U.Nonempty → r ∉ U → (enteringArcs G A U).Nonempty) :
    ∀ u v, G.joined (A.image Prod.fst) u v := by
  have hroot (S : Shore G) (hs : S.Nonempty) (hc : G.cut (A.image Prod.fst) S = ∅) : r ∈ S := by
    by_contra hr
    obtain ⟨⟨e,b⟩,he⟩ := hA S hs hr
    obtain ⟨hm,hSrc,hDst⟩ := (mem_enteringArcs G _ _ _).mp he
    have hEq := (cut_eq_empty_iff G _ S).mp hc e (mem_image_of_mem _ hm)
    cases b
    · exact hSrc (hEq.mpr hDst)
    · exact hSrc (hEq.mp hDst)
  have hJoin (v : V G) : G.joined (A.image Prod.fst) v r := by
    apply (joined_iff G _ _ _).mpr
    intro S hc
    constructor
    · intro hv
      exact hroot S ⟨v,hv⟩ hc
    · intro hr
      by_contra hv
      have hComplement : G.cut (A.image Prod.fst) (univ \ S) = ∅ := by
        apply (cut_eq_empty_iff G _ _).mpr
        intro e he
        simpa only [mem_sdiff,mem_univ,true_and] using not_congr ((cut_eq_empty_iff G _ S).mp hc e he)
      have hne : (univ \ S).Nonempty := ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩⟩
      exact (mem_sdiff.mp (hroot _ hne hComplement)).2 hr
  exact fun u v => joined_trans G (hJoin u) (joined_symm G (hJoin v))

lemma spanningArcs_spec {S : Edges G} {w : E G → ℚ} {r : V G} {p : Fin (G.m+G.m) → ℚ}
    (hp : (G.spanningNetwork S w r).feasible p) (hb : ∀ i, p i = 0 ∨ p i = 1) :
    (G.spanningArcs p).image Prod.fst ⊆ S ∧ ∀ u v, G.joined ((G.spanningArcs p).image Prod.fst) u v := by
  have hBinary (i : Fin (G.m+G.m)) : p i = if G.bidirectedArc i ∈ G.spanningArcs p then 1 else 0 := by
    rcases hb i with hi | hi <;> simp [spanningArcs,hi]
  constructor
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    have ha' : 0 < p (G.bidirectedArc.symm a) := (mem_filter.mp ha).2
    by_contra hn
    have hu := (hp.1 (G.bidirectedArc.symm a)).2
    simp only [spanningNetwork,bidirectedPurchase,Equiv.apply_symm_apply,hn,decide_false,Bool.false_eq_true,ite_false] at hu
    exact (not_le_of_gt ha') hu
  · apply G.spanningArcs_connected r
    intro U hU hr
    have hLower := hp.2 U hU hr
    have hCut : directedCutValue (G.spanningNetwork S w r).tail (G.spanningNetwork S w r).head p U =
        (enteringArcs G (G.spanningArcs p) U).card := by
      rw [← directedCutValue_incidence G]
      unfold directedCutValue
      apply Fintype.sum_equiv G.bidirectedArc
      intro i
      rw [hBinary i]
      rfl
    rw [hCut] at hLower
    apply card_pos.mp
    exact_mod_cast (show (1:ℚ) ≤ _ from hLower)

theorem minimum_spanning_scan {S F : Edges G} (hF : G.forest F) (hFS : F ⊆ S)
    {w : E G → ℚ} (hw : ∀ e, 0 ≤ w e) (hZero : ∀ e ∈ F, w e = 0) (r : V G)
    {p : Fin (G.m+G.m) → ℚ} (hp : (G.spanningNetwork S w r).feasible p)
    (hb : ∀ i, p i = 0 ∨ p i = 1)
    (hOpt : ∀ q, (G.spanningNetwork S w r).feasible q →
      (∑ i, (G.spanningNetwork S w r).price i * p i) ≤ ∑ i, (G.spanningNetwork S w r).price i * q i) :
    let A := (G.spanningArcs p).image Prod.fst
    let T := G.forestScan A F
    G.tree T ∧ F ⊆ T ∧ T ⊆ S ∧ ∀ U, G.tree U → U ⊆ S → (∑ e ∈ T, w e) ≤ ∑ e ∈ U, w e := by
  let D := G.spanningArcs p
  let A := D.image Prod.fst
  let T := G.forestScan A F
  obtain ⟨hAS,hJoin⟩ := G.spanningArcs_spec hp hb
  obtain ⟨hFT,hTSub,hForest,hSpan⟩ := G.forestScan_spec A F hF
  refine ⟨⟨hForest,fun u v => G.joined_of_spans hSpan (hJoin u v)⟩,hFT,hTSub.trans (union_subset hFS hAS),?_⟩
  intro U hU hUS
  have hFA : (∑ e ∈ F ∪ A, w e) = ∑ e ∈ A, w e := by
    calc
      _ = ∑ e ∈ A ∪ (F \ A), w e := by rw [union_sdiff_self_eq_union,union_comm]
      _ = (∑ e ∈ A, w e) + ∑ e ∈ F \ A, w e := by
        apply sum_union
        exact disjoint_left.mpr fun e he ha => (mem_sdiff.mp ha).2 he
      _ = _ := by rw [sum_eq_zero (fun e he => hZero e (mem_sdiff.mp he).1),add_zero]
  have hCost : (∑ i, (G.spanningNetwork S w r).price i * p i) = ∑ a ∈ D, w a.1 := by
    have hBinary (a : Arc G) : p (G.bidirectedArc.symm a) = if a ∈ D then 1 else 0 := by
      rcases hb (G.bidirectedArc.symm a) with hi | hi <;> simp [D,spanningArcs,hi]
    rw [show (∑ i, (G.spanningNetwork S w r).price i * p i) =
      ∑ a : Arc G, w a.1 * p (G.bidirectedArc.symm a) from Fintype.sum_equiv G.bidirectedArc _ _
        (fun i => by simp only [Equiv.symm_apply_apply]; rfl)]
    simp only [hBinary,mul_ite,mul_one,mul_zero,← sum_filter]
    rw [show univ.filter (fun a => a ∈ D) = D by simp]
  calc
    _ ≤ ∑ e ∈ F ∪ A, w e := sum_le_sum_of_subset_of_nonneg hTSub (fun e _ _ => hw e)
    _ = ∑ e ∈ A, w e := hFA
    _ ≤ ∑ a ∈ D, w a.1 := sum_image_le_of_nonneg (fun e _ => hw e)
    _ = ∑ i, (G.spanningNetwork S w r).price i * p i := hCost.symm
    _ ≤ ∑ i, (G.spanningNetwork S w r).price i * G.spanningPoint U r i := hOpt _ (G.spanningPoint_feasible hU hUS w r)
    _ = _ := G.spanningPoint_cost S U w r

end WeightedECSS.Graph
