module

public import Solution.Paths.ContractedPieces
public import Solution.Paths.PieceMasks
public import Solution.Paths.MixedCertificate
import Solution.Graph.ContractionEncoding
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.MaskOperations
import Solution.Paths.Retention
import Solution.Paths.PruneConditions
import Mathlib.Tactic

/-! Purchase the closed connectors and retain a mixed certificate between the working pieces. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

namespace Graph

variable (G : Graph)

@[expose] def interPieceLinks (P J X : Edges G) : Edges G :=
  let N := G.collapsedGraph (G.closedPathEdges P J)
  let A := G.openPathEdges P J
  let B := G.betweenPieces P J X
  (List.finRange N.m).foldl (N.pruneLink A B) B

@[expose] def betweenPurchase (P J X : Edges G) : Edges G := (G.closedPathEdges P J ∩ J) ∪ G.interPieceLinks P J X

theorem interPieceLinks_spec {P J X : Edges G} (hD : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) :
    let A := G.openPathEdges P J
    let Z := G.closedPathEdges P J
    let B := G.betweenPieces P J X
    let Y := G.interPieceLinks P J X
    Y ⊆ B ∧ Y.card ≤ 2*(G.closedPieces P J).card+4*(G.openPieces P J).card ∧
      ∀ e ∈ B \ Y, G.protectedLabel (Z ∪ (A ∪ Y)) e := by
  let A := G.openPathEdges P J
  let Z := G.closedPathEdges P J
  let N := G.collapsedGraph Z
  let B := G.betweenPieces P J X
  let Y := G.interPieceLinks P J X
  let I := G.contractedClosedPieces P J
  have hZ := G.closedPathEdges_protected hD hloop
  have hb := G.collapsed_between_pieces (X := X) hZ
  have hA := G.collapsed_open_paths hD hloop
  obtain ⟨hI,hIs,hCard,hComp⟩ := G.collapsed_pieces_budget hD hloop
  have hs := prune_mixed_links_spec N A B hA I hI hIs
  have hc : Y.card ≤ 2*I.card+4*(N.components A \ I).card := hs.2
  rw [hCard,hComp] at hc
  refine ⟨hs.1.1,hc,fun e he => ?_⟩
  have he' : N.protectedLabel (A ∪ Y) e := protected_of_retained N hA ((N.betweenChildren_iff_exterior A B).mp hb) hs.1 e he
  exact (G.quotient_robust hZ (A ∪ Y) (G.ends e).1 (G.ends e).2).mp he'

theorem betweenPurchase_card {P J X : Edges G} (hD : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) :
    (G.betweenPurchase P J X).card ≤ (∑ C ∈ G.closedPieces P J, ((G.internal J C).card+2)) + 4*(G.openPieces P J).card := by
  let K := G.closedPieces P J
  let Z := G.closedPathEdges P J
  let Y := G.interPieceLinks P J X
  have hK : Z ∩ J ⊆ K.biUnion (G.internal J) := by
    intro f hf
    obtain ⟨hz,hj⟩ := mem_inter.mp hf
    obtain ⟨C,hC,hfC⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hj,(mem_filter.mp hfC).2⟩⟩
  have hcard : (Z ∩ J).card ≤ ∑ C ∈ K, (G.internal J C).card := (card_le_card hK).trans card_biUnion_le
  have hs := G.interPieceLinks_spec (X := X) hD hloop
  have hb : (G.betweenPurchase P J X).card ≤ (Z ∩ J).card + Y.card := card_union_le _ _
  rw [sum_add_distrib,Finset.sum_const_nat (fun _ _ => rfl),Nat.mul_comm K.card 2]
  change (G.betweenPurchase P J X).card ≤ (∑ C ∈ K, (G.internal J C).card) + 2*K.card + 4*(G.openPieces P J).card
  have hcost : Y.card ≤ 2*K.card+4*(G.openPieces P J).card := hs.2.1
  omega

theorem protected_from_replaced {A B : Edges G} {u v : V G} (h : ∀ e ∈ A, e ∈ B ∨ G.protectedLabel B e)
    (hA : G.robust A u v) : G.robust B u v := by
  intro S hs
  by_contra! hsmall
  have hsub : G.cut A S ⊆ G.cut B S := by
    intro e he
    obtain ⟨he,hcross⟩ := (G.mem_cut_iff _ _ _).mp he
    rcases h e he with he | hp
    · exact (G.mem_cut_iff _ _ _).mpr ⟨he,hcross⟩
    · exact (hsmall.not_ge (G.cut_card_of_protected hp ((G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,hcross⟩))).elim
  exact hsmall.not_ge ((hA S hs).trans (card_le_card hsub))

theorem joined_from_replaced {A B : Edges G} (h : ∀ e ∈ A, e ∈ B ∨ G.protectedLabel B e)
    {u v : V G} (hA : G.joined A u v) : G.joined B u v := by
  intro S hs
  obtain ⟨e,he⟩ := hA S hs
  obtain ⟨he,hcross⟩ := (G.mem_cut_iff _ _ _).mp he
  rcases h e he with he | hp
  · exact ⟨e,(G.mem_cut_iff _ _ _).mpr ⟨he,hcross⟩⟩
  · have hh := G.cut_card_of_protected hp ((G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,hcross⟩)
    exact card_pos.mp (by omega)

end Graph

@[expose] def betweenPurchaseInput (G : Graph) (P J X : Edges G) : Word :=
  frameFields [graphWord G,setWord J,setWord (P ∪ J),pieceRowsWord G P J] (setWord X)

noncomputable def Machine.betweenPurchase : Machine :=
  let G := Machine.frameField 0
  let J := Machine.frameField 1
  let T := Machine.frameField 2
  let rows := Machine.frameField 3
  let X := Machine.dropFrameFields 4
  let ctx := G.pairOutput
  let Z := (ctx (rows.pairOutput T)).compose (Machine.pieceEdgeMask false)
  let outside := (ctx (rows.pairOutput X)).compose (Machine.pieceEdgeMask true)
  let A := (T.pairOutput Z).compose (Machine.zipMasks fun a b => a && !b)
  let N := (G.pairOutput Z).compose Machine.collapseMarkedEdges
  let Y := (N.concatOutput (A.concatOutput outside)).compose Machine.mixedCertificate
  let closed := (Z.pairOutput J).compose (Machine.zipMasks Bool.and)
  (closed.pairOutput Y).compose (Machine.zipMasks Bool.or)

set_option maxHeartbeats 600000 in
theorem Machine.runs_betweenPurchase (G : Graph) (P J X : Edges G) (hD : ∀ v, G.degree (P ∪ J) v ≤ 2)
    (hloop : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) :
    Machine.betweenPurchase.runs (betweenPurchaseInput G P J X) (setWord (G.betweenPurchase P J X)) := by
  let T := P ∪ J
  let Z := G.closedPathEdges P J
  let A := G.openPathEdges P J
  let E := G.betweenPieces P J X
  let N := G.collapsedGraph Z
  let Y := G.interPieceLinks P J X
  let fields := [graphWord G,setWord J,setWord T,pieceRowsWord G P J]
  let w := betweenPurchaseInput G P J X
  have hg := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hj := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord X) 2 (by simp [fields])
  have hr := Machine.runs_frameField fields (setWord X) 3 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 4 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  change (Machine.frameField 1).runs w (setWord J) at hj
  change (Machine.frameField 2).runs w (setWord T) at ht
  change (Machine.frameField 3).runs w (pieceRowsWord G P J) at hr
  change (Machine.dropFrameFields 4).runs w (setWord X) at hx
  have hZ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hr ht)) (Machine.runs_closedPieceMask G P J)
  have hE := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hr hx)) (Machine.runs_betweenPieceMask G P J X)
  have hS := Machine.runs_zipMasks (fun a b => a && !b) (setWord T) (setWord Z) (by simp [setWord])
  rw [zipMasks_setWord (fun a b => a && !b) T Z (T \ Z) (by simp [Bool.decide_and,decide_not]),← G.openPathEdges_eq_sdiff P J] at hS
  have hA := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ ht hZ) hS
  have hN := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg hZ) (Machine.runs_collapseMarkedEdges G Z)
  have hP := Machine.runs_mixedCertificate_prefix N A E [] (G.collapsed_open_paths hD hloop)
    ((N.betweenChildren_iff_exterior A E).mp (G.collapsed_between_pieces (G.closedPathEdges_protected hD hloop)))
  simp only [List.append_nil,List.append_assoc] at hP
  have hY := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ w _ _ hN
    (Machine.runs_concatOutput _ _ w _ _ hA hE)) hP
  have hzj := Machine.runs_zipMasks Bool.and (setWord Z) (setWord J) (by simp [setWord])
  rw [zipMasks_setWord Bool.and Z J (Z ∩ J) (by simp [Bool.decide_and])] at hzj
  have hclosed := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hZ hj) hzj
  have hzY := Machine.runs_zipMasks Bool.or (setWord (Z ∩ J)) (setWord Y) (by simp [setWord])
  rw [zipMasks_setWord Bool.or (Z ∩ J) Y ((Z ∩ J) ∪ Y) (by simp [Bool.decide_or])] at hzY
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hclosed hY) hzY

end WeightedECSS
