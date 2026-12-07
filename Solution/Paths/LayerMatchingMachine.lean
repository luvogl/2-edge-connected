module

public import Solution.Paths.LayerArcInputs
public import Solution.Paths.MatchingTableEncoding
public import Solution.Paths.MatchingTrimEncoding
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphPrefix
import Solution.Paths.LoadBanks

/-! Cap the layer arcs and encode the input to matching decomposition. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.layerCappedVector (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) : Fin (G.m+G.m) → ℚ :=
  cappedGuide G g s ∘ G.bidirectedArc

lemma Graph.matchingLoad_rank (G : Graph) (tail : Bool) (p : Arc G → ℚ) (C : FreeComponent G) :
    matchingLoad (G.layerMatching.side tail) (p ∘ G.bidirectedArc) (G.componentRanks C) =
      matchingLoad (fun a => G.comp (nearEndpoint G tail a)) p C := by
  simp only [matchingLoad,sum_filter]
  apply Fintype.sum_equiv G.bidirectedArc
  intro i
  cases tail <;> simp [MatchingSystem.side,Graph.layerMatching,nearEndpoint,G.componentRanks.injective.eq_iff]

lemma Graph.capSide_rank (G : Graph) (tail : Bool) (p : Arc G → ℚ) :
    capSide (G.layerMatching.side tail) (p ∘ G.bidirectedArc) =
      capSide (fun a => G.comp (nearEndpoint G tail a)) p ∘ G.bidirectedArc := by
  funext i
  have h : G.layerMatching.side tail i = G.componentRanks (G.comp (nearEndpoint G tail (G.bidirectedArc i))) := by
    cases tail <;> rfl
  rw [capSide,h,G.matchingLoad_rank]
  rfl

lemma Graph.layerCappedVector_spec (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) :
    capSide (G.layerMatching.side false) (capSide (G.layerMatching.side true) (G.layerRawVector s g)) =
      G.layerCappedVector s g := by
  simp only [Graph.layerRawVector,G.capSide_rank,Graph.layerCappedVector,cappedGuide]

lemma Graph.layerCappedVector_feasible (G : Graph) (K : ℚ) (s : G.levelState (layers K))
    (g : Guide G) (h : G.pathContext K (realPoint g)) : G.layerMatching.scaledFeasible 1 (G.layerCappedVector s g) := by
  have hCap := capped_layer_weights_spec G K g h s
  refine (G.layerMatching.scaledFeasible_iff 1 _).mpr ⟨zero_le_one,fun a => (hCap.1 (G.bidirectedArc a)).1,?_,?_⟩
  · intro u
    obtain ⟨C,rfl⟩ := G.componentRanks.surjective u
    have he := G.matchingLoad_rank true (cappedGuide G g s) C
    exact he.symm ▸ hCap.2.1 C
  · intro u
    obtain ⟨C,rfl⟩ := G.componentRanks.surjective u
    have he := G.matchingLoad_rank false (cappedGuide G g s) C
    exact he.symm ▸ hCap.2.2.1 C

private noncomputable def encodeCappedLayer : Machine :=
  let dim := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let k := args.compose Machine.keepFrameContext
  let dataWord := args.compose Machine.takeFramePayload
  let table := dataWord.compose Machine.keepFrameContext
  let rows := (dim.pairOutput (k.pairOutput table)).compose Machine.assembleMatchingRows
  let left := (dim.pairOutput dataWord).compose (Machine.capMatching true)
  let right := (dim.pairOutput (table.pairOutput left)).compose (Machine.capMatching false)
  rows.pairOutput right

private lemma runs_encodeCappedLayer (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) :
    encodeCappedLayer.runs (layerMatchingInput G s g)
      (frameWord (G.layerMatching.matchingTable (matchingRowOrder (G.m+G.m) G.k)) (vectorWord (G.layerCappedVector s g))) := by
  let B := G.layerMatching
  let m := List.replicate (G.m+G.m) true
  let k := List.replicate G.k true
  let T := B.rankTable
  let raw := G.layerRawVector s g
  let dataWord := frameWord T (vectorWord raw)
  let args := frameWord k dataWord
  let input := layerMatchingInput G s g
  have hm := Machine.runs_keepFrameContext m args
  have ha := Machine.runs_takeFramePayload m args
  have hK := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext k dataWord)
  have hD := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload k dataWord)
  have hT := Machine.runs_compose _ _ _ _ _ hD (Machine.runs_keepFrameContext T (vectorWord raw))
  have hRows := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm
    (Machine.runs_pairOutput _ _ input _ _ hK hT)) (Machine.runs_assembleMatchingRows B)
  have hL := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm hD)
    (Machine.runs_capMatching B true raw)
  have hC := Machine.runs_capMatching B false (capSide (B.side true) raw)
  have hWord : vectorWord (capSide (B.side false) (capSide (B.side true) raw)) = vectorWord (G.layerCappedVector s g) :=
    congrArg vectorWord (G.layerCappedVector_spec s g)
  rw [hWord] at hC
  have hR := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hm
    (Machine.runs_pairOutput _ _ input _ _ hT hL)) hC
  exact Machine.runs_pairOutput _ _ input _ _ hRows hR

noncomputable def Machine.layeredPathForestWith (K : ℚ) (masksOnly : Bool) : Machine :=
  let run := (Machine.prepareLayerArcs (layers K)).compose (encodeCappedLayer.compose Machine.matchingMixture)
  (Machine.graphPrefix.pairOutput run).compose (if masksOnly then Machine.renderLayeredMasks else Machine.renderLayeredOutcomes)

noncomputable def Machine.layeredPathForest (K : ℚ) : Machine := Machine.layeredPathForestWith K false

theorem Machine.runs_layeredPathForestWith (G : Graph) (K : ℚ) (g : Guide G) (h : G.pathContext K (realPoint g))
    (masksOnly : Bool)
    (s : G.levelState (layers K)) :
    ∃ xs, MatchingLaw G.layerMatching xs 1 (G.layerCappedVector s g) ∧
      (Machine.layeredPathForestWith K masksOnly).runs (graphWord G ++ guideWord g ++ G.stateWord s)
        (if masksOnly then wordBatch ((G.layeredOutcomeList xs).map (fun a => setWord a.1.2))
          else mixWord G.outcomeWord (G.layeredOutcomeList xs)) := by
  obtain ⟨xs,_,hLaw,hSolve⟩ := Machine.runs_matchingMixture G.layerMatching (matchingRowOrder (G.m+G.m) G.k)
    (G.layerCappedVector s g) (G.layerCappedVector_feasible K s g h)
  let tail := guideWord g ++ G.stateWord s
  let input := graphWord G ++ tail
  have hGraph := Machine.runs_graphPrefix G tail
  have hPrep := Machine.runs_prepareLayerArcs G s g
  rw [List.append_assoc] at hPrep
  have hBuilt := Machine.runs_compose _ _ _ _ _ hPrep
    (Machine.runs_compose _ _ _ _ _ (runs_encodeCappedLayer G s g) hSolve)
  have hRender : (if masksOnly then Machine.renderLayeredMasks else Machine.renderLayeredOutcomes).runs
      (frameWord (graphWord G) (wordBatch (xs.map matchingItemWord)))
      (if masksOnly then wordBatch ((G.layeredOutcomeList xs).map (fun a => setWord a.1.2))
        else mixWord G.outcomeWord (G.layeredOutcomeList xs)) := by
    cases masksOnly
    · exact Machine.runs_renderLayeredOutcomes G xs
    · exact Machine.runs_renderLayeredMasks G xs
  have hRun := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hGraph hBuilt) hRender
  exact ⟨xs,hLaw,by simpa only [Machine.layeredPathForestWith,input,tail,List.append_assoc] using hRun⟩

theorem Machine.runs_layeredPathForest (G : Graph) (K : ℚ) (g : Guide G) (h : G.pathContext K (realPoint g))
    (s : G.levelState (layers K)) :
    ∃ xs, MatchingLaw G.layerMatching xs 1 (G.layerCappedVector s g) ∧
      (Machine.layeredPathForest K).runs (graphWord G ++ guideWord g ++ G.stateWord s)
        (mixWord G.outcomeWord (G.layeredOutcomeList xs)) :=
  Machine.runs_layeredPathForestWith G K g h false s

end BoundedWeights
