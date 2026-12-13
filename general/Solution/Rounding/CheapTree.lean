module

public import Solution.Rounding.CheapInput
public import Solution.Rounding.GreedyMachine
import Solution.Graph.Connectivity
import Solution.Ascending.ResetInput
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.FiniteLookup
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! The cheap-tree test returns a covered tree or an encoded violated thin row. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

namespace CheapInput

private def prepare (h : ℚ) : Machine :=
  let refs := referenceArgs.machine.compose Machine.initialReference
  let treePrefix := graph.append (tree.append root)
  let guideData := deficit.pair (guide.pair treePrefix)
  (guideData.machine.pairOutput refs).compose (GreedyInput.run h)

private def finish : Machine :=
  let out := Machine.keepFrameContext
  let data := Machine.takeFramePayload
  let T := data.compose tree.machine
  let r := data.compose root.machine
  let aux := out.compose Machine.dropBit
  let mark := out.compose Machine.firstBit
  let buy := (T.pairOutput aux).compose (Machine.zipMasks Bool.or)
  let reject := (Machine.constantWord [true]).concatOutput (T.concatOutput (r.concatOutput aux))
  let accept := (Machine.constantWord [false]).concatOutput buy
  mark.chooseQuery reject accept

private theorem runs_finishReject (a : CheapInput) (W : Finset (Edges a.G)) :
    finish.runs (frameWord (true :: familyWord W) a.word)
      (true :: (setWord a.T ++ (natWord a.r.val ++ familyWord W))) := by
  let o := true :: familyWord W
  let w := frameWord o a.word
  have ho := Machine.runs_keepFrameContext o a.word
  have hd := Machine.runs_takeFramePayload o a.word
  have ht := Machine.runs_compose _ _ _ _ _ hd (tree.runs a)
  have hr := Machine.runs_compose _ _ _ _ _ hd (root.runs a)
  have ha := Machine.runs_compose _ _ _ _ _ ho (Machine.runs_dropBit true (familyWord W))
  have hm := Machine.runs_compose _ _ _ _ _ ho (Machine.runs_firstBit true (familyWord W))
  exact Machine.runs_chooseQuery _ _ _ hm (fun _ => Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w [true])
    (Machine.runs_concatOutput _ _ w _ _ ht (Machine.runs_concatOutput _ _ w _ _ hr ha))) (by simp)

private theorem runs_finishPurchase (a : CheapInput) (H : Edges a.G) :
    finish.runs (frameWord (false :: setWord H) a.word) (false :: setWord (a.T ∪ H)) := by
  let o := false :: setWord H
  let w := frameWord o a.word
  have ho := Machine.runs_keepFrameContext o a.word
  have hd := Machine.runs_takeFramePayload o a.word
  have ht := Machine.runs_compose _ _ _ _ _ hd (tree.runs a)
  have ha := Machine.runs_compose _ _ _ _ _ ho (Machine.runs_dropBit false (setWord H))
  have hm := Machine.runs_compose _ _ _ _ _ ho (Machine.runs_firstBit false (setWord H))
  have hz := Machine.runs_zipMasks Bool.or (setWord a.T) (setWord H) (by simp [setWord])
  rw [zipMasks_setWord Bool.or a.T H (a.T ∪ H) (by simp [Bool.decide_or])] at hz
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ ht ha) hz
  exact Machine.runs_chooseQuery _ _ _ hm (by simp)
    (fun _ => Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w [false]) hb)

private theorem runs_prepare (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) (a : CheapInput)
    (hn : 2 ≤ a.G.n) (hD : a.G.packing a.r a.D) (hT : a.G.treeFor a.T)
    (hsub : a.T ⊆ a.G.proj a.D ∪ a.R ∪ a.G.free) :
    ∃ U out, a.G.InitialReference a.D a.R a.T a.r U ∧ CheapRun a.G h (realPoint a.g) a.u a.T U out ∧
      (prepare h).runs a.word (GreedyInput.output out) := by
  obtain ⟨U,hU,hRef⟩ := Machine.runs_initialReference a.G a.r a.D a.R a.T hn hD hT hsub
  let b : GreedyInput := ⟨a.G,a.u,a.g,a.T,a.r,hT⟩
  obtain ⟨out,hout,hRun⟩ := GreedyInput.runs_greedy h hh hh' b U hU.reference
  have hU' := Machine.runs_compose _ _ _ _ _ (referenceArgs.runs a) (by
    simpa only [referenceInput] using hRef)
  have hb := (deficit.pair (guide.pair (graph.append (tree.append root)))).runs a
  have hb' : (deficit.pair (guide.pair (graph.append (tree.append root)))).machine.runs a.word b.tickWord := by
    simpa only [GreedyInput.tickWord,GreedyInput.treePrefix,List.append_assoc,b,vectorWord,guideWord_flatMap] using hb
  exact ⟨U,out,hU,hout,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hb' hU') hRun⟩

end CheapInput

noncomputable def Machine.cheapTreeTest (h : ℚ) : Machine :=
  (((CheapInput.prepare h).pairOutput Machine.identityWord).compose CheapInput.finish)

set_option maxHeartbeats 650000 in
theorem Machine.runs_cheapTreeTest (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∀ (G : Graph) (g : Guide G) (r : V G) (D : Arcs G) (R T : Edges G) (u : ℚ),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g ++ natWord r.val ++ G.arcsWord D ++
        setWord R ++ setWord T ++ ratWord u
      G.context x → G.packing r D → G.treeFor T → T ⊆ G.proj D ∪ R ∪ G.free →
      smallA h ≤ u → u ≤ 1/2 → (G.price T : ℝ) ≤ (1 - (u : ℝ))*z →
      G.arcPrice D + G.price R ≤ (2 + (u : ℝ)^2/100)*z →
        (∃ H, (Machine.cheapTreeTest h).runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (u : ℝ)^2/100)*z) ∨
        ∃ w, (Machine.cheapTreeTest h).runs input (true :: w) ∧ G.thinViolation h x w := by
  intro G g r D R T u x z input hctx hD hT hsub hu hU ht hc
  let a : CheapInput := ⟨G,g,r,D,R,T,u⟩
  have hi : input = a.word := by simp only [input,CheapInput.word,CheapInput.tail,a,List.append_assoc]
  have hu₀ : 0 ≤ u := (by unfold smallA; positivity : 0 ≤ smallA h).trans hu
  have h0 : (0 : ℝ) ≤ u := by exact_mod_cast hu₀
  have h1 : (u : ℝ) ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hU
    push_cast at h
    exact h
  obtain ⟨W,out,hW,hR,hM⟩ := CheapInput.runs_prepare h hh hh' a hctx.1 hD hT hsub
  have h := G.cheap_run_bound hR hu hu₀ hU hctx.2.2.2.2 (fun _ => hW.reference)
  have hargs := Machine.runs_pairOutput _ _ a.word _ _ hM (Machine.runs_identityWord a.word)
  rw [hi]
  cases out with
  | inl V =>
    obtain ⟨hRef,hNo⟩ := h
    let w := setWord T ++ (natWord r.val ++ familyWord V)
    exact Or.inr ⟨w,Machine.runs_compose _ _ _ _ _ hargs (CheapInput.runs_finishReject a V),
      ⟨T,r,V,hT,hRef,hNo,by simp only [w,List.append_assoc]⟩⟩
  | inr H =>
    obtain ⟨hcover,hcost⟩ := h
    have hfeas := G.feasible_of_route_cover hT.1 (fun e he => hcover e (hW.covers he))
    have hInit : (G.price T : ℝ) + (G.familyPrice T W : ℝ) ≤ (2+(u : ℝ)^2/100)*z := by
      simpa only [add_comm (G.price T : ℝ) (G.familyPrice T W : ℝ)] using hW.budget.trans hc
    have hbound := Graph.cheap_saving_arithmetic h0 h1 hctx.2.2.2.2.le ht hInit hcost
    have hprice : (G.price (T ∪ H) : ℝ) ≤ (G.price T : ℝ) + (G.price H : ℝ) := by
      exact_mod_cast G.cheap_price_union_le T H
    exact Or.inl ⟨T ∪ H,Machine.runs_compose _ _ _ _ _ hargs (CheapInput.runs_finishPurchase a H),
      hfeas,hprice.trans hbound⟩

set_option maxHeartbeats 650000 in
theorem cheap_tree_test (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (r : V G) (D : Arcs G) (R T : Edges G) (u : ℚ),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g ++ natWord r.val ++ G.arcsWord D ++
        setWord R ++ setWord T ++ ratWord u
      G.context x → G.packing r D → G.treeFor T → T ⊆ G.proj D ∪ R ∪ G.free →
      smallA h ≤ u → u ≤ 1/2 → (G.price T : ℝ) ≤ (1 - (u : ℝ))*z →
      G.arcPrice D + G.price R ≤ (2 + (u : ℝ)^2/100)*z →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (u : ℝ)^2/100)*z) ∨
        ∃ w, M.runs input (true :: w) ∧ G.thinViolation h x w := by
  exact ⟨Machine.cheapTreeTest h,Machine.runs_cheapTreeTest h hh hh'⟩

end WeightedECSS
