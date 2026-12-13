module

public import Solution.Paths.LocalPiecePurchase
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Solution.Paths.LongIntervals
import Solution.Paths.LongCoverage
import Mathlib.Tactic

/-! Transfer the local purchases and the heavy cut witnesses to the original graph. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def Graph.pieceLong (G : Graph) (P J X : Edges G) (C : Shore G) : Edges G :=
  (G.internal X C).filter fun e => 2 ≤ (G.route (G.internal (P ∪ J) C) e ∩ G.internal J C).card

@[expose] def Graph.pieceNonterminal (G : Graph) (F P J X : Edges G) (C : Shore G) : Edges G :=
  (G.pieceLong P J X C).filter fun e => ¬ G.localTerminals F e

structure PieceGuarantees (G : Graph) (g : Guide G) (F P J X : Edges G) (C : Shore G)
    (H A B : Edges G) : Prop where
  ordinary_subset : H ⊆ G.internal X C
  ordinary_connectors : G.internal J C ⊆ H
  ordinary_bound : H.card ≤ 2*((G.pieceChildren F C).card-1)
  ordinary_protected : ∀ e ∈ G.pieceLong P J X C, G.protectedLabel (G.internal P C ∪ H) e
  saving_subset : A ⊆ G.internal X C
  saving_bound : (A.card : ℝ) ≤ ((G.pieceChildren F C).card : ℝ)-1+9*(G.pieceChildren F C).card/10+8
  saving_protected : ∀ e ∈ ((G.pieceLong P J X C).filter (G.localTerminals F)) ∪ (G.internal J C \ A),
    G.protectedLabel (G.internal P C ∪ A) e
  heavy_subset : B ⊆ G.pieceNonterminal F P J X C
  heavy_bound : (B.card : ℝ) ≤ G.mass (realPoint g) (G.pieceNonterminal F P J X C)/tinyT
  heavy_cover : ∀ (S : Shore G) (f : E G), G.cut (G.internal (P ∪ J) C) S = {f} →
    (tinyT : ℝ) ≤ G.mass (realPoint g) (G.cut (G.pieceNonterminal F P J X C) S) →
    ∃ e ∈ G.cut B S, e ≠ f

set_option maxHeartbeats 650000 in
theorem PiecePurchases.guarantees {G : Graph} {g : Guide G} {F X R J : Edges G} {U : Finset (Shore G)}
    (h : G.provisional F X R J U) (hy : ∀ e ∈ X, 0 ≤ realPoint g e) {C : Shore G} (hc : C ∈ G.usedOpenPieces (F \ R) J)
    {H A B : Edges G} (hp : PiecePurchases G g (F \ R) J X C H A B) :
    PieceGuarantees G g F (F \ R) J X C H A B := by
  obtain ⟨hn,hp⟩ := hp
  let N := G.shoreGraph C hn
  let P := G.internal (F \ R) C
  let K := G.internal J C
  let T := G.internal ((F \ R) ∪ J) C
  let Y := G.internal X C
  let L := G.pieceLong (F \ R) J X C
  let V := G.pieceNonterminal F (F \ R) J X C
  let L' := L.filter (G.localTerminals F)
  have heq : T = P ∪ K := G.internal_union _ _ _
  have hs : P ∪ K ⊆ G.internal univ C := heq ▸ G.internal_supported _ _
  have hP : P ⊆ G.internal univ C := G.internal_supported _ _
  obtain ⟨ht,_,hd,hnc⟩ := G.open_piece_inputs h hc hn
  have hc' := (mem_filter.mp (mem_filter.mp hc).1).1
  have hused := (mem_filter.mp hc).2
  have hroute {e : E G} (he : e ∈ Y) : N.route (P ∪ K) e = G.route T e := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    change N.path (P ∪ K) _ _ = G.route T e
    rw [G.shoreGraph_path C hn hs ha hb,← heq]
    rfl
  have hterm {e : E G} (he : e ∈ Y) : N.localTerminals P e ↔ G.localTerminals F e := by
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    change (N.degree P (G.shoreIndex C hn (G.ends e).1) ≤ 1 ∧ N.degree P (G.shoreIndex C hn (G.ends e).2) ≤ 1) ↔ _
    rw [G.shoreGraph_degree C hn hP ha,G.shoreGraph_degree C hn hP hb,G.degree_on_used_piece h hc' hused ha,
      G.degree_on_used_piece h hc' hused hb]
    rfl
  have hL : N.chainCandidates P K Y false = L := by
    ext e
    simp only [chainCandidates,pieceLong,mem_filter,Bool.false_eq_true,false_implies,and_true,L,Y]
    exact ⟨fun ⟨he,h⟩ => ⟨he,hroute he ▸ h⟩,fun ⟨he,h⟩ => ⟨he,(hroute he).symm ▸ h⟩⟩
  have hL' : N.chainCandidates P K Y true = L' := by
    ext e
    simp only [chainCandidates,L',pieceLong,L,mem_filter,true_implies]
    exact ⟨fun ⟨he,h1,h2⟩ => ⟨⟨he,hroute he ▸ h1⟩,(hterm he).mp h2⟩,
      fun ⟨⟨he,h1⟩,h2⟩ => ⟨he,(hroute he).symm ▸ h1,(hterm he).mpr h2⟩⟩
  have hV : N.chainCandidates P K Y false \ N.chainCandidates P K Y true = V := by
    rw [hL,hL']
    ext e
    simp only [V,pieceNonterminal,L',mem_sdiff,mem_filter,L]
    tauto
  have hKY : K ⊆ Y := filter_subset_filter _ (G.provisional_connectors_subset h)
  have hLY : L ⊆ Y := filter_subset _ _
  have hHY : H ⊆ Y := hp.ordinary_subset.trans (by rw [hL]; exact union_subset hKY hLY)
  have hAY : A ⊆ Y := hp.saving_subset.trans (by rw [hL']; exact union_subset hKY ((filter_subset _ _).trans hLY))
  have fromLocal {D : Edges G} (hD : D ⊆ Y) {e : E G} (he : e ∈ Y)
      (hR : N.protectedLabel (P ∪ D) e) : G.protectedLabel (P ∪ D) e :=
    (G.shoreGraph_robust C hn (union_subset hP (hD.trans (G.internal_supported _ _)))
      (mem_filter.mp he).2.1 (mem_filter.mp he).2.2).mp hR
  have hBs : B ⊆ V := hV ▸ hp.heavy_subset
  have hBb : (B.card : ℝ) ≤ G.mass (realPoint g) V/tinyT := hV ▸ hp.heavy_bound
  refine ⟨hHY,hp.ordinary_connectors,by rw [← hnc]; exact hp.ordinary_bound,?_,
    hAY,by rw [← hnc]; exact hp.saving_bound,?_,hBs,hBb,?_⟩
  · intro e he
    exact fromLocal hHY (hLY he) (hp.ordinary_protected e (hL ▸ he))
  · intro e he
    have heY : e ∈ Y := (mem_union.mp he).elim (fun h => hLY (mem_filter.mp h).1) (fun h => hKY (mem_sdiff.mp h).1)
    exact fromLocal hAY heY (hp.saving_protected e (hL' ▸ he))
  · intro S f hf hmass
    obtain ⟨r,hO,hcover⟩ := hp.heavy_cover
    rw [hV] at hcover
    let pos := N.longPosition P K r false f
    have hfT : f ∈ P ∪ K := by
      have hf' : f ∈ G.cut T S := hf ▸ mem_singleton_self f
      exact heq ▸ (G.mem_cut_iff _ _ _).mp hf' |>.1
    have hcut : G.cut V S ⊆ V.filter (fun e => pos ∈ interval (N.longLeft P K r false) (N.longRight P K r false) e) := by
      intro e he
      obtain ⟨heV,hcross⟩ := (G.mem_cut_iff _ _ _).mp he
      have heY : e ∈ Y := hLY (mem_filter.mp heV).1
      have hj := G.working_piece_joined hc' (mem_filter.mp heY).2.1 (mem_filter.mp heY).2.2
      have hroute' : f ∈ G.route T e := mem_filter.mpr ⟨heq ▸ hfT,hj,
        fun h => hcross ((G.joined_erase_iff_of_singleton_cut hf hj).mp h)⟩
      have hN : f ∈ N.route (P ∪ K) e := hroute heY ▸ hroute'
      exact mem_filter.mpr ⟨heV,(N.route_iff_longPosition ht hO hd false (by simp) hfT).mp hN⟩
    have hle : G.mass (realPoint g) (G.cut V S) ≤ intervalMass (N.longLeft P K r false) (N.longRight P K r false)
        V (realPoint g) pos := by
      unfold mass intervalMass
      apply sum_le_sum_of_subset_of_nonneg hcut
      intro e he _
      have heY : e ∈ Y := hLY (mem_filter.mp (mem_filter.mp he).1).1
      exact hy e (mem_filter.mp heY).1
    obtain ⟨e,he,hpos⟩ := mem_biUnion.mp (hcover pos (hmass.trans hle))
    have heV := hBs he
    have heL : e ∈ L := (mem_filter.mp heV).1
    have heY := hLY heL
    have hN := (N.route_iff_longPosition ht hO hd false (by simp) hfT).mpr hpos
    have hfRoute : f ∈ G.route T e := hroute heY ▸ hN
    have h := (mem_filter.mp hfRoute).2
    have heS : e ∈ G.cut B S := (G.mem_cut_iff _ _ _).mpr
      ⟨he,fun hside => h.2 ((G.joined_erase_iff_of_singleton_cut hf h.1).mpr hside)⟩
    have hNL : e ∈ N.chainCandidates P K Y false := hL ▸ heL
    exact ⟨e,heS,fun hn => (N.long_not_tree ht (mem_filter.mp hNL).2.1) (hn.symm ▸ hfT)⟩

end WeightedECSS
