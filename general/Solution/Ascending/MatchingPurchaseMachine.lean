module

public import Solution.Ascending.MergerPathRule
public import Solution.Ascending.MergerChoiceBudget
public import Solution.Paths.WitnessedPurchases
import Solution.Exchanges.PackingLists
import Solution.Machines.BatchLength
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.FlagCounts
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphRows
import Solution.Machines.IndexedMinimum
import Solution.Machines.MaskRanks
import Solution.Machines.UnaryLookups
import Solution.Parameters
import Mathlib.Tactic

/-! Run both local purchase options for a matching and select the cheapest support outcome. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb.Merger

private structure QueryInput where
  c : Merger
  g : Guide c.G
  R : Edges c.G
  realGuide : c.a.x = realPoint g
  splits : c.Splits R

private def QueryInput.header (a : QueryInput) : Word :=
  frameWord [decide a.c.save] (frameWord (graphWord a.c.scopedGraph) (frameWord (guideWord a.g)
    (frameWord (setWord a.c.scopedForest) (frameWord (setWord a.c.X) (frameWord (setWord a.R) (familyWord a.c.scopedEligible))))))

private abbrev Single := (a : QueryInput) × Edges a.c.G
private def singleWord (s : Single) : Word := frameWord s.1.header (setWord s.2)

private def pathsInput : WordQuery singleWord (fun a => witnessedPurchaseInput a.1.c.scopedGraph a.1.g
    a.1.c.scopedForest a.1.c.X a.1.R a.2 a.1.c.scopedEligible) :=
  let raw := WordQuery.id singleWord
  let data := raw.left.right
  data.left.pair (data.right.left.pair (data.right.right.left.pair
    (data.right.right.right.left.pair (data.right.right.right.right.left.pair (raw.right.pair data.right.right.right.right.right)))))

private def readPieceCount : WordQuery QueryInput.header (fun a => List.replicate a.c.G.m true) :=
  (WordQuery.id QueryInput.header).right.left.mapOutput Machine.edgeCount fun a => by
    simpa only [List.append_nil] using Machine.runs_edgeCount a.c.scopedGraph []

private abbrev PathReplies := (s : Single) × Edges s.1.c.G × Edges s.1.c.G
private def pathRepliesWord (w : PathReplies) : Word :=
  frameWord w.1.1.header (setWord w.2.1 ++ setWord w.2.2 ++ setWord (w.1.1.c.openChainConnectors w.1.1.R w.1.2))

private def chooseMode : WordQuery pathRepliesWord (fun a => frameWord (setWord (if a.1.1.c.save then a.2.2 else a.2.1))
    (setWord (a.1.1.c.openChainConnectors a.1.1.R a.1.2))) :=
  let raw := WordQuery.id pathRepliesWord
  let n := raw.left.pipe (readPieceCount.reindex fun a : PathReplies => a.1.1)
  let ord : WordQuery pathRepliesWord (fun a => frameWord (setWord a.2.1)
      (setWord a.2.2 ++ setWord (a.1.1.c.openChainConnectors a.1.1.R a.1.2))) :=
    (n.pair raw.right).mapOutput Machine.frameCountedPrefix fun a => by
      simpa only [Function.comp_def,setWord,List.length_ofFn,List.append_assoc] using Machine.runs_frameCountedPrefix (setWord a.2.1)
        (setWord a.2.2 ++ setWord (a.1.1.c.openChainConnectors a.1.1.R a.1.2))
  let sav : WordQuery pathRepliesWord (fun a => frameWord (setWord a.2.2) (setWord (a.1.1.c.openChainConnectors a.1.1.R a.1.2))) :=
    (n.pair ord.right).mapOutput Machine.frameCountedPrefix fun a => by
      simpa only [Function.comp_def,setWord,List.length_ofFn] using Machine.runs_frameCountedPrefix (setWord a.2.2)
        (setWord (a.1.1.c.openChainConnectors a.1.1.R a.1.2))
  let H := raw.left.left.choose sav.left ord.left |>.castOutput (right := fun a => setWord (if a.1.1.c.save then a.2.2 else a.2.1))
    fun a => by by_cases h : a.1.1.c.save <;> simp [h]
  H.pair sav.right

private def matchingCaseResult (M : Machine) : Machine :=
  ((WordQuery.id singleWord).left.machine.pairOutput (pathsInput.machine.compose M)).compose chooseMode.machine

private structure Outcome (a : QueryInput) (J H : Edges a.c.G) : Prop where
  rule : a.c.a.largeRule a.c.i a.c.A a.c.C a.c.save H (a.c.openChainConnectors a.R J)
  cost : (H.card : ℝ) ≤ if a.c.save then
    2*a.c.kids.card - ((a.c.kids.card : ℝ) - a.c.twoCycles a.R J)/10 + 17*a.c.pieces a.R J + a.c.a.terminalError a.c.i a.c.C a.c.save/tinyT
    else 2*a.c.kids.card + 16*a.c.pieces a.R J

private theorem runs_matchingCaseResult (M : Machine)
    (hM : ∀ (G : Graph) (y : Guide G) (F X R J : Edges G) (U : Finset (Shore G)),
      G.provisional F X R J U → (∀ e, 0 ≤ y e) →
      let k := (G.components F).card
      let p := (G.openPieces (F \ R) J).card
      let v₂ := G.twoCycleCount (F \ R) J
      let Q := G.nonterminalMass F X U (realPoint y)
      ∃ H A W, M.runs (witnessedPurchaseInput G y F X R J U) (setWord H ++ setWord A ++ setWord (G.openConnectors (F \ R) J)) ∧
        G.EndWitnesses F R J X W ∧ W ⊆ H ∧ W ⊆ A ∧ G.chainPurchase F X R J H ∧ G.chainPurchase F X R J A ∧
        (∀ e ∈ G.localDeferrals F X H, G.consecutive F J e) ∧
        (∀ S, (G.cut (F ∪ A) S).card = 1 → G.mass (realPoint y) (G.openCrossings F X J A S) ≤ tinyT) ∧
        H.card ≤ 2*k + 16*p ∧ (A.card : ℝ) ≤ 2*k - ((k : ℝ) - v₂)/10 + 17*p + Q/tinyT)
    (a : QueryInput) (J : Edges a.c.G) (hJ : a.c.Matching J) :
    ∃ H, (matchingCaseResult M).runs (singleWord ⟨a,J⟩) (frameWord (setWord H) (setWord (a.c.openChainConnectors a.R J))) ∧
      Outcome a J H := by
  let c := a.c
  let N := c.scopedGraph
  let F := c.scopedForest
  have hg (e : E c.G) : 0 ≤ a.g e := by
    have h := (c.boxed.1 e).1
    change (0 : ℝ) ≤ a.c.a.x e at h
    rw [a.realGuide] at h
    change (0 : ℝ) ≤ (a.g e : ℝ) at h
    exact_mod_cast h
  obtain ⟨H,A,W,hRun,hW,hWH,hWA,hH,hA,hShort,hMass,hHB,hAB⟩ := hM N a.g F c.X a.R J c.scopedEligible
    (c.provisional hJ a.splits) hg
  have hRaw := Machine.runs_compose _ _ _ _ _ (pathsInput.runs ⟨a,J⟩) hRun
  have hpair := Machine.runs_pairOutput _ _ _ _ _ ((WordQuery.id singleWord).left.runs ⟨a,J⟩) hRaw
  have hOut : (matchingCaseResult M).runs (singleWord ⟨a,J⟩)
      (frameWord (setWord (if a.c.save then A else H)) (setWord (a.c.openChainConnectors a.R J))) :=
    Machine.runs_compose _ _ _ _ _ hpair (chooseMode.runs ⟨⟨a,J⟩,H,A⟩)
  have hCount : (N.components F).card = c.kids.card := c.scoped_count
  have hQ := c.nonterminal_mass_bound
  rw [a.realGuide] at hQ
  by_cases hs : c.save
  · refine ⟨A,?_,⟨c.matching_rule hJ a.splits hA hW hWA (fun h => (h hs).elim) ?_,?_⟩⟩
    · rwa [ite_eq_left (show a.c.save from hs)] at hOut
    · intro S hS
      rw [ite_eq_left hs,a.realGuide]
      exact hMass S hS
    · have hAdd := div_le_div_of_nonneg_right hQ (show (0 : ℝ) ≤ tinyT from Rat.cast_nonneg.mpr tinyT_pos.le)
      change (A.card : ℝ) ≤ 2*((N.components F).card : ℝ) - (((N.components F).card : ℝ) - c.twoCycles a.R J)/10 +
        17*c.pieces a.R J + N.nonterminalMass F c.X c.scopedEligible (realPoint a.g)/tinyT at hAB
      rw [hCount] at hAB
      rw [ite_eq_left hs]
      change N.nonterminalMass F c.X c.scopedEligible (realPoint a.g)/tinyT ≤ c.a.terminalError c.i c.C c.save/tinyT at hAdd
      change (A.card : ℝ) ≤ 2*(c.kids.card : ℝ) - ((c.kids.card : ℝ) - c.twoCycles a.R J)/10 +
        17*c.pieces a.R J + c.a.terminalError c.i c.C c.save/tinyT
      linarith only [hAB,hAdd]
  · refine ⟨H,?_,⟨c.matching_rule hJ a.splits hH hW hWH (fun _ => hShort) ?_,?_⟩⟩
    · rwa [ite_eq_right (show ¬ a.c.save from hs)] at hOut
    · intro S hS
      have hNone : N.openCrossings F c.X J H S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact (mem_filter.mp he).2 (hShort e ((N.mem_cut_iff _ _ _).mp (mem_filter.mp he).1).1)
      rw [ite_eq_right hs,hNone]
      exact le_rfl
    · change H.card ≤ 2*(N.components F).card + 16*c.pieces a.R J at hHB
      rw [hCount] at hHB
      rw [ite_eq_right hs]
      exact_mod_cast hHB

private abbrev MixtureArgs := (a : QueryInput) × Mix (Edges a.c.G)

private def mixtureWord (u : MixtureArgs) : Word := frameWord u.1.header (mixWord setWord u.2)

private def framedMixture (u : MixtureArgs) : Word :=
  frameWord u.1.header (wordBatch (u.2.map (weightedMaskItem setWord)))

private def prepareMixture : WordQuery mixtureWord framedMixture :=
  let raw := WordQuery.id mixtureWord
  let n := raw.left.pipe (readPieceCount.reindex Sigma.fst)
  let w := (n.pair raw.right).mapOutput Machine.frameWeightedMasks (fun a =>
    Machine.runs_frameWeightedMasks setWord a.1.c.G.m a.2 (fun _ => by simp [setWord]))
  raw.left.pair w

private abbrev IndexedAtom := (u : MixtureArgs) × Fin u.2.length

private def indexedAtomWord (v : IndexedAtom) : Word := frameWord (List.replicate v.2.val true) (framedMixture v.1)

private def selectAtom : WordQuery indexedAtomWord (fun a => singleWord ⟨a.1.1,a.1.2.get a.2 |>.1⟩) :=
  let raw := WordQuery.id indexedAtomWord
  let w : WordQuery indexedAtomWord (fun a => weightedMaskItem setWord (a.1.2.get a.2)) :=
    (raw.left.pair raw.right.right).mapOutput Machine.batchAt fun a => by
      have h := Machine.runs_batchAt (a.1.2.map (weightedMaskItem setWord)) a.2.val (by simpa only [List.length_map] using a.2.isLt)
      simpa only [List.getElem_map,List.get_eq_getElem] using h
  raw.right.left.pair w.left

private def purchaseOnAtom (M : Machine) : Machine := selectAtom.machine.compose (matchingCaseResult M)

private def natCardAsRat : Machine :=
  (Machine.constantWord [false]).concatOutput (Machine.identityWord.concatOutput (Machine.constantWord (natWord 1)))

private theorem runs_natCardAsRat (n : ℕ) : natCardAsRat.runs (natWord n) (ratWord (n : ℚ)) := by
  have h := Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_constantWord (natWord n) [false])
    (Machine.runs_concatOutput _ _ _ _ _ (Machine.runs_identityWord (natWord n)) (Machine.runs_constantWord (natWord n) (natWord 1)))
  have hn : ¬ ((n : ℚ) < 0) := not_lt_of_ge (Nat.cast_nonneg n)
  simpa [natCardAsRat,ratWord,hn] using h

private def purchaseCostOnAtom (M : Machine) : Machine :=
  (purchaseOnAtom M).compose (Machine.keepFrameContext.compose (Machine.countFlags.compose natCardAsRat))

private theorem runs_purchaseCostOnAtom (M : Machine) {v : IndexedAtom} {H K : Edges v.1.1.c.G}
    (h : (purchaseOnAtom M).runs (indexedAtomWord v) (frameWord (setWord H) (setWord K))) :
    (purchaseCostOnAtom M).runs (indexedAtomWord v) (ratWord (H.card : ℚ)) := by
  have hC := Machine.runs_countFlags (setWord H)
  rw [setWord_countP] at hC
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext _ _)
    (Machine.runs_compose _ _ _ _ _ hC (runs_natCardAsRat H.card)))

private def choosePurchase (M : Machine) : Machine :=
  let raw := WordQuery.id framedMixture
  let n := raw.right.mapOutput Machine.batchUnaryLength (fun a => by
    simpa only [List.length_map] using Machine.runs_batchUnaryLength (a.2.map (weightedMaskItem setWord)))
  (prepareMixture.pipe (n.pair raw)).machine.compose (Machine.indexedMinimum (purchaseCostOnAtom M) (purchaseOnAtom M))

private theorem matching_purchase : ∃ M : Machine, ∀ a : QueryInput, ∀ w : Mix (Edges a.c.G),
    distribution w → (∀ b ∈ w, a.c.Matching b.1) →
    (∀ e, mean w (fun J => a.c.G.incidence J e) ≤ a.c.a.x e) →
    (a.c.kids.card : ℝ)-271*a.c.smallError ≤ mean w (fun J => J.card) →
    (a.c.save → a.c.complementaryMass ≤ (1-(10^12)⁻¹)*(a.c.kids.card : ℝ)) →
    ∃ H K, M.runs (mixtureWord ⟨a,w⟩) (frameWord (setWord H) (setWord K)) ∧
      a.c.a.largeRule a.c.i a.c.A a.c.C a.c.save H K ∧ (H.card : ℝ) ≤ a.c.a.largeBudget a.c.i a.c.C a.c.save := by
  obtain ⟨M,hM⟩ := witnessed_purchases
  refine ⟨choosePurchase M,?_⟩
  intro a w hw hFit hMarg hMean hLow
  let c := a.c
  let v : MixtureArgs := ⟨a,w⟩
  have hPos : 0 < w.length := by
    by_contra! h
    have hn : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [distribution,hn] at hw
  have hSupport (J : Edges c.G) (hJ : J ∈ w.map Prod.fst) : c.Matching J := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hJ
    exact hFit t ht
  choose H hr hS using fun (J : {J : Edges c.G // J ∈ w.map Prod.fst}) =>
    runs_matchingCaseResult M hM a J.1 (hSupport J.1 J.2)
  let atom (i : Fin w.length) : {J : Edges c.G // J ∈ w.map Prod.fst} :=
    ⟨(w.get i).1,List.mem_map.mpr ⟨w.get i,List.get_mem w i,rfl⟩⟩
  let K (j : Edges c.G) := c.openChainConnectors a.R j
  let out (i : Fin w.length) := frameWord (setWord (H (atom i))) (setWord (K (atom i).val))
  have hRun (i : Fin w.length) :
      (purchaseOnAtom M).runs (indexedAtomWord ⟨v,i⟩) (out i) :=
    Machine.runs_compose _ _ _ _ _ (selectAtom.runs ⟨v,i⟩) (hr (atom i))
  obtain ⟨i,hi,hBest⟩ := Machine.runs_indexedMinimum (purchaseCostOnAtom M) (purchaseOnAtom M) hPos
    (framedMixture v) (fun i => ((H (atom i)).card : ℚ)) out
    (fun i => runs_purchaseCostOnAtom M (hRun i)) hRun
  let cost (j : Edges c.G) : ℝ := if h : j ∈ w.map Prod.fst then (H ⟨j,h⟩).card else 0
  have hOnCost (b : Edges c.G × ℚ) (hb : b ∈ w) : cost b.1 = (H ⟨b.1,List.mem_map_of_mem hb⟩).card := by
    unfold cost
    rw [dite_eq_left (List.mem_map_of_mem hb)]
  have hCmp (b : Edges c.G × ℚ) (hb : b ∈ w) : ((H (atom i)).card : ℝ) ≤ cost b.1 := by
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
    rw [hOnCost b hb]
    have h := hi j
    have hEq : atom j = ⟨b.1,List.mem_map_of_mem hb⟩ := Subtype.ext (congrArg Prod.fst hj)
    rw [hEq] at h
    exact_mod_cast h
  have hCost := c.matching_choice_budget a.splits w hw hFit hMean hMarg hLow cost _ hCmp (fun j hj => by
    rw [hOnCost j hj]
    exact (hS ⟨j.1,List.mem_map_of_mem hj⟩).cost)
  let raw := WordQuery.id framedMixture
  let len := raw.right.mapOutput Machine.batchUnaryLength (fun a => by
    simpa only [List.length_map] using Machine.runs_batchUnaryLength (a.2.map (weightedMaskItem setWord)))
  have hData := (prepareMixture.pipe (len.pair raw)).runs v
  exact ⟨H (atom i),K (atom i).val,Machine.runs_compose _ _ _ _ _ hData hBest,(hS (atom i)).rule,hCost⟩

end WeightedECSS.Graph.Climb.Merger
