module

public import Solution.Paths.EndWitnessEncoding
public import Solution.Paths.PathsAndCycles
import Solution.Paths.WorkingInput
import Solution.Paths.PieceMasks
import Solution.Graph.Connectivity
import Solution.Machines.CountedWords
import Solution.Machines.Composition
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Parameters
import Mathlib.Tactic

/-! Include the end witnesses and the retained open connectors in both purchase options. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

@[expose] def witnessedPurchaseInput (G : Graph) (y : Guide G) (F X R J : Edges G) (U : Finset (Shore G)) : Word :=
  frameWord (graphWord G) (frameWord (guideWord y)
    (frameWord (setWord F) (frameWord (setWord X) (frameWord (setWord R) (frameWord (setWord J) (familyWord U))))))

private structure PurchaseInput where
  G : Graph
  y : Guide G
  F : Edges G
  X : Edges G
  R : Edges G
  J : Edges G
  U : Finset (Shore G)
  valid : G.provisional F X R J U

private def PurchaseInput.word (a : PurchaseInput) : Word := witnessedPurchaseInput a.G a.y a.F a.X a.R a.J a.U

private abbrev PurchaseInput.openC (a : PurchaseInput) := a.G.openConnectors (a.F \ a.R) a.J

private def flattenedPurchase : WordQuery PurchaseInput.word (fun a => pathsAndCyclesInput a.G a.y a.F a.X a.R a.J a.U) :=
  let raw := WordQuery.id PurchaseInput.word
  (raw.left.append (raw.right.left.append (raw.right.right.left.append (raw.right.right.right.left.append
    (raw.right.right.right.right.left.append (raw.right.right.right.right.right.left.append raw.right.right.right.right.right.right)))))).castOutput
      fun a => by simp only [pathsAndCyclesInput,List.append_assoc]

private def endWitnessPacket : WordQuery PurchaseInput.word (fun a => endWitnessInput a.G a.F a.R a.J a.X) :=
  let raw := WordQuery.id PurchaseInput.word
  raw.left.pair (raw.right.right.left.pair (raw.right.right.right.right.left.pair
    (raw.right.right.right.right.right.left.pair raw.right.right.right.left)))

private def workingPacket : WordQuery PurchaseInput.word (fun a => workingInput a.G a.y (a.F \ a.R) a.J a.X) :=
  flattenedPurchase.mapOutput Machine.prepareWorkingInput fun a =>
    Machine.runs_prepareWorkingInput a.G a.y a.F a.X a.R a.J a.U a.valid.2.2.2.2.2.2.2
      (fun _ hf => a.G.provisional_loopless a.valid hf)

private def openConnectorMask : WordQuery PurchaseInput.word (fun a => setWord a.openC) :=
  let g := workingPacket.left
  let rows := workingPacket.right.right.right.right.right.left
  let T := workingPacket.right.right.right.right.left
  let closed := (g.pair (rows.pair T)).mapOutput (Machine.pieceEdgeMask false)
    (fun a => Machine.runs_closedPieceMask a.G (a.F \ a.R) a.J)
  let J := (WordQuery.id PurchaseInput.word).right.right.right.right.right.left
  (J.pair closed).mapOutput (Machine.zipMasks (fun a b => a && !b)) fun a => by
    let C := a.G.closedPathEdges (a.F \ a.R) a.J
    have h := Machine.runs_zipMasks (fun a b => a && !b) (setWord a.J) (setWord C)
      (by simp [setWord])
    rw [zipMasks_setWord (fun a b => a && !b) a.J C (a.J \ C) (fun e => by simp [Bool.decide_and,decide_not])] at h
    change (Machine.zipMasks (fun a b => a && !b)).runs (frameWord (setWord a.J) (setWord C))
      (setWord (a.G.openConnectors (a.F \ a.R) a.J))
    rw [a.G.openConnectors_eq_sdiff]
    exact h

private def purchaseWidth : WordQuery PurchaseInput.word (fun a => List.replicate a.G.m true) :=
  (WordQuery.id PurchaseInput.word).left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.G []

private abbrev RawPurchases := (a : PurchaseInput) × Edges a.G × Edges a.G × Edges a.G

private def purchaseReplyWord (b : RawPurchases) : Word :=
  frameWord (frameWord (List.replicate b.1.G.m true) (setWord b.2.1 ++ setWord b.2.2.1)) (setWord b.2.2.2)

private def materializePurchase : WordQuery purchaseReplyWord (fun b => setWord (b.2.1 ∪ b.2.2.2) ++ setWord (b.2.2.1 ∪ b.2.2.2)) :=
  let raw := WordQuery.id purchaseReplyWord
  let fields := raw.left.mapOutput Machine.frameCountedPrefix fun b => by
    simpa only [setWord,List.length_ofFn] using Machine.runs_frameCountedPrefix (setWord b.2.1) (setWord b.2.2.1)
  let W := raw.right
  let H := (fields.left.pair W).mapOutput (Machine.zipMasks (· || ·)) fun b => by
    have h := Machine.runs_zipMasks (· || ·) (setWord b.2.1) (setWord b.2.2.2) (by simp [setWord])
    rwa [zipMasks_setWord (· || ·) b.2.1 b.2.2.2 (b.2.1 ∪ b.2.2.2) (by simp [Bool.decide_or])] at h
  let A := (fields.right.pair W).mapOutput (Machine.zipMasks (· || ·)) fun b => by
    have h := Machine.runs_zipMasks (· || ·) (setWord b.2.2.1) (setWord b.2.2.2) (by simp [setWord])
    rwa [zipMasks_setWord (· || ·) b.2.2.1 b.2.2.2 (b.2.2.1 ∪ b.2.2.2) (by simp [Bool.decide_or])] at h
  H.append A

private def includeEndWitnesses (M : Machine) : Machine :=
  let base := flattenedPurchase.machine.compose M
  let witnesses := endWitnessPacket.machine.compose Machine.endWitnesses
  ((purchaseWidth.machine.pairOutput base).pairOutput witnesses).compose materializePurchase.machine

private theorem saving_witness_mass {G : Graph} {x : Point G} {F X R J A A' : Edges G}
    (hx : ∀ e, 0 ≤ x e) (hA : G.chainPurchase F X R J A) (hLe : A ⊆ A')
    (hMass : ∀ S, (G.cut (F ∪ A) S).card = 1 → (G.openCrossings F X J A S).Nonempty →
      G.mass x (G.openCrossings F X J A S) < (tinyT : ℝ)) :
    ∀ S, (G.cut (F ∪ A') S).card = 1 → G.mass x (G.openCrossings F X J A' S) ≤ (tinyT : ℝ) := by
  intro S hs
  have hD : G.openCrossings F X J A' S ⊆ G.openCrossings F X J A S :=
    filter_subset_filter _ (G.cut_mono (G.localDeferrals_antitone hLe) _)
  by_cases hn : (G.openCrossings F X J A' S).Nonempty
  · obtain ⟨e,he⟩ := hn
    obtain ⟨heD,hcross⟩ := (G.mem_cut_iff _ _ _).mp (mem_filter.mp he).1
    have heA := (G.mem_cut_iff _ _ _).mp (mem_filter.mp (hD he)).1 |>.1
    have hj := hA.2.2.1 e (mem_filter.mp heA).1
    have hCut : (G.cut (F ∪ A) S).Nonempty := by
      by_contra hn
      exact hcross ((G.joined_iff _ _ _).mp hj _ (not_nonempty_iff_eq_empty.mp hn))
    have hCard := card_le_card (G.cut_mono (union_subset_union (subset_refl F) hLe) S)
    have hp := card_pos.mpr hCut
    have hh := hMass S (by omega) ⟨e,hD he⟩
    exact ((sum_le_sum_of_subset_of_nonneg hD fun e _ _ => hx e).trans_lt hh).le
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact (show (0 : ℝ) ≤ tinyT from Rat.cast_nonneg.mpr tinyT_pos.le)

theorem witnessed_purchases : ∃ M : Machine, ∀ (G : Graph) (y : Guide G) (F X R J : Edges G) (U : Finset (Shore G)),
    G.provisional F X R J U → (∀ e, 0 ≤ y e) →
    let k := (G.components F).card
    let p := (G.openPieces (F \ R) J).card
    let v₂ := G.twoCycleCount (F \ R) J
    let Q := G.nonterminalMass F X U (realPoint y)
    ∃ H A W, M.runs (witnessedPurchaseInput G y F X R J U) (setWord H ++ setWord A ++ setWord (G.openConnectors (F \ R) J)) ∧
      G.EndWitnesses F R J X W ∧ W ⊆ H ∧ W ⊆ A ∧ G.chainPurchase F X R J H ∧ G.chainPurchase F X R J A ∧
      (∀ e ∈ G.localDeferrals F X H, G.consecutive F J e) ∧
      (∀ S, (G.cut (F ∪ A) S).card = 1 → G.mass (realPoint y) (G.openCrossings F X J A S) ≤ tinyT) ∧
      H.card ≤ 2*k + 16*p ∧ (A.card : ℝ) ≤ 2*k - ((k : ℝ) - v₂)/10 + 17*p + Q/tinyT := by
  obtain ⟨M,hM⟩ := paths_and_cycles
  refine ⟨(includeEndWitnesses M).concatOutput openConnectorMask.machine,?_⟩
  intro G y F X R J U h hy
  let a : PurchaseInput := ⟨G,y,F,X,R,J,U,h⟩
  obtain ⟨H,A,hRun,hH,hA,hShort,hMass,hHB,hAB⟩ := hM G y F X R J U h fun e _ => hy e
  obtain ⟨W,hW,hw⟩ := Machine.runs_endWitnesses G F R J X U h
  have hH' : G.chainPurchase F X R J (H ∪ W) := G.chainPurchase_mono hH subset_union_left (union_subset hH.1 hw.subset)
  have hA' : G.chainPurchase F X R J (A ∪ W) := G.chainPurchase_mono hA subset_union_left (union_subset hA.1 hw.subset)
  have hd := Machine.runs_compose _ _ _ _ _ (flattenedPurchase.runs a) hRun
  have hr := Machine.runs_compose _ _ _ _ _ (endWitnessPacket.runs a) hW
  have hMain := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (purchaseWidth.runs a) hd) hr) (materializePurchase.runs ⟨a,H,A,W⟩)
  refine ⟨H ∪ W,A ∪ W,W,Machine.runs_concatOutput _ _ _ _ _ hMain (openConnectorMask.runs a),hw,
    subset_union_right,subset_union_right,hH',hA',fun e he => hShort e (G.localDeferrals_antitone subset_union_left he),?_,?_,?_⟩
  · apply saving_witness_mass (G := G) (F := F) (X := X) (R := R) (J := J) (A := A) (hA := hA) (hLe := subset_union_left)
    · intro e
      change (0 : ℝ) ≤ (y e : ℝ)
      exact_mod_cast hy e
    · exact fun S hs hd => (hMass S hs hd).2
  · have hh := card_union_le H W
    have hw := hw.bound
    omega
  · have hh : ((A ∪ W).card : ℝ) ≤ A.card + W.card := by exact_mod_cast card_union_le A W
    have hw' : (W.card : ℝ) ≤ 2*(G.openPieces (F \ R) J).card := by exact_mod_cast hw.bound
    linarith only [hh,hw',hAB]

end WeightedECSS
