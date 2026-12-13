module

public import Solution.Exchanges.PackingTrees
public import Solution.Exchanges.TerminalBounds
public import Solution.Rounding.CheapTree
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Test the packing tree and run the cheap-tree purchase in the low-cost regime. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private structure PackingCosts where
  input : PackingInput
  m : ℚ
  nonzero : rationalSpend input.G input.g ≠ 0

private def packingCostsWord (a : PackingCosts) : Word :=
  frameWord (ratWord a.m) (frameWord (ratWord (rationalSpend a.input.G a.input.g)) a.input.word)

private def sufficientMST (h : ℚ) : WordQuery packingCostsWord (fun a =>
    [decide ((1-smallA h)*rationalSpend a.input.G a.input.g < a.m)]) :=
  let fields := WordQuery.id packingCostsWord
  let factor := WordQuery.const packingCostsWord (ratWord (1-smallA h))
  (factor.mulRat fields.right.left).lessRat fields.left

private def deficit (a : PackingCosts) : ℚ := min (1/2 : ℚ) (1-a.m/rationalSpend a.input.G a.input.g)

private def deficitWord : WordQuery packingCostsWord (fun a => ratWord (deficit a)) :=
  let fields := WordQuery.id packingCostsWord
  let quotient := (fields.left.pair fields.right.left).mapOutput Machine.divideRat fun a =>
    Machine.runs_divideRat a.m _ a.nonzero
  let v := (WordQuery.const packingCostsWord (ratWord 1)).subRat quotient
  let half := WordQuery.const packingCostsWord (ratWord (1/2))
  ((v.lessRat half).choose v half).castOutput fun a => by
    unfold deficit
    by_cases h : 1-a.m/rationalSpend a.input.G a.input.g < 1/2
    · simp only [decide_eq_true h,ite_true,min_eq_right h.le]
    · simp only [decide_eq_false h,Bool.false_eq_true,ite_false,min_eq_left (le_of_not_gt h)]

private def cheapRequest (h : ℚ) : Machine :=
  let old := (WordQuery.id packingCostsWord).right.right
  let G := old.pipe (PackingInput.graph.reindex PackingCosts.input)
  let g := old.pipe (PackingInput.guide.reindex PackingCosts.input)
  let r := old.pipe (PackingInput.root.reindex PackingCosts.input)
  let D := old.pipe (PackingInput.arcs.reindex PackingCosts.input)
  let R := old.pipe (PackingInput.emptyMask.reindex PackingCosts.input)
  let head := G.append (g.append (r.append (D.append R)))
  let paid := old.machine.compose (PackingInput.tree true)
  (head.machine.concatOutput (paid.concatOutput deficitWord.machine)).compose (Machine.cheapTreeTest h)

private theorem runs_cheapRequest (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) (a : PackingCosts)
    (hctx : a.input.G.context (realPoint a.input.g)) (hD : a.input.G.packing a.input.r a.input.D)
    (hM : (a.m : ℝ) = a.input.G.packingMST a.input.D) (hm₀ : 0 ≤ a.m)
    (hpot : a.input.G.potential h a.input.D ≤ (2+(nu h : ℝ))*a.input.G.z (realPoint a.input.g))
    (hlow : (a.m : ℝ) ≤ (1-(smallA h : ℝ))*a.input.G.z (realPoint a.input.g)) :
    let G := a.input.G
    let x := realPoint a.input.g
    (∃ H, (cheapRequest h).runs (packingCostsWord a) (false :: setWord H) ∧ G.feasible H ∧
        (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*G.z x) ∨
      ∃ w, (cheapRequest h).runs (packingCostsWord a) (true :: w) ∧ G.thinViolation h x w := by
  let p := a.input
  let G := p.G
  let x := realPoint p.g
  let b : ℚ := ∑ e ∈ p.D, G.c e.1
  have hb : (b : ℝ) = G.arcPrice p.D := by simp only [b,Graph.arcPrice,Rat.cast_sum]; rfl
  have hp : (b : ℝ) + (nu h : ℝ)*a.m ≤ (2+(nu h : ℝ))*G.z x := by rw [hb,hM]; exact hpot
  obtain ⟨hu₀,hu₁,hm,ha,heps⟩ := Graph.terminal_discount hh hh' hctx.2.2.2.2 hm₀ hlow hp (rationalSpend_cast G p.g)
  let u := deficit a
  obtain ⟨T,hT,hTr,hTS,hCost⟩ := PackingInput.runs_freeTree p hD hctx.2.1
  have hTsub : T ⊆ G.proj p.D ∪ (∅ : Edges G) ∪ G.free := by simpa only [union_empty] using hTS
  have ht : (G.price T : ℝ) ≤ (1-(u : ℝ))*G.z x := hCost.trans (hM ▸ hm)
  have hc : G.arcPrice p.D + (G.price (∅ : Edges G) : ℝ) ≤ (2+(u : ℝ)^2/100)*G.z x := by
    rw [show G.price (∅ : Edges G) = 0 by simp [Graph.price],Rat.cast_zero,add_zero,← hb]
    exact ha
  have hδ := mul_le_mul_of_nonneg_right heps hctx.2.2.2.2.le
  let fields := WordQuery.id packingCostsWord
  let old := fields.right.right
  let P := old.pipe (PackingInput.graph.reindex PackingCosts.input)
  let g := old.pipe (PackingInput.guide.reindex PackingCosts.input)
  let r := old.pipe (PackingInput.root.reindex PackingCosts.input)
  let D := old.pipe (PackingInput.arcs.reindex PackingCosts.input)
  let R := old.pipe (PackingInput.emptyMask.reindex PackingCosts.input)
  let pre := P.append (g.append (r.append (D.append R)))
  have ht' := Machine.runs_compose _ _ _ _ _ (old.runs a) hT
  have hargs := Machine.runs_concatOutput _ _ (packingCostsWord a) _ _ (pre.runs a)
    (Machine.runs_concatOutput _ _ _ _ _ ht' (deficitWord.runs a))
  -- The public test is the machine used by this branch.
  have hTest := Machine.runs_cheapTreeTest h hh hh' G p.g p.r p.D ∅ T u hctx hD hTr hTsub hu₀ hu₁ ht hc
  rcases hTest with ⟨H,hM,hFeas,hC⟩ | ⟨w,hM,hw⟩
  · have hOut : (cheapRequest h).runs (packingCostsWord a) (false :: setWord H) :=
      Machine.runs_compose _ _ _ _ _ (by simpa only [List.append_assoc,Function.comp_apply,u,G,p] using hargs) hM
    refine Or.inl ⟨H,hOut,hFeas,?_⟩
    change (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*G.z x
    change (epsilon h : ℝ)*G.z x ≤ (u : ℝ)^2/100*G.z x at hδ
    change (G.price H : ℝ) ≤ (2-(u : ℝ)^2/100)*G.z x at hC
    linarith only [hδ,hC]
  · have hOut : (cheapRequest h).runs (packingCostsWord a) (true :: w) :=
      Machine.runs_compose _ _ _ _ _ (by simpa only [List.append_assoc,Function.comp_apply,u,G,p] using hargs) hM
    exact Or.inr ⟨w,hOut,hw⟩

noncomputable def Machine.terminalPacking (h : ℚ) : Machine :=
  let report := PackingInput.minimumValue.pairOutput (PackingInput.spend.machine.pairOutput Machine.identityWord)
  let act := (sufficientMST h).machine.chooseQuery (Machine.constantWord []) (cheapRequest h)
  report.compose act

set_option maxHeartbeats 650000 in
theorem Machine.runs_terminalPacking (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (G : Graph) (g : Guide G) (r : V G) (D : Arcs G) :
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g ++ natWord r.val ++ G.arcsWord D
      G.context x → G.packing r D → G.potential h D ≤ (2 + (nu h : ℝ))*z →
        ((Machine.terminalPacking h).runs input [] ∧
          (1 - (smallA h : ℝ))*z < G.packingMST D ∧ G.packingMST D ≤ 101/100*z ∧
          G.arcPrice D ≤ (2 + (epsilon h : ℝ))*z ∧
          G.arcPrice D - 2*G.packingMST D ≤ 3*(smallA h : ℝ)*z) ∨
        (∃ H, (Machine.terminalPacking h).runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*z) ∨
        ∃ v, (Machine.terminalPacking h).runs input (true :: v) ∧ G.thinViolation h x v := by
  intro x z input hctx hD hpot
  let p : PackingInput := ⟨G,g,r,D⟩
  obtain ⟨m,hm,hm₀,hRun⟩ := PackingInput.runs_minimumValue p hD hctx.2.1
  have hz : 0 < z := hctx.2.2.2.2
  have he : (rationalSpend G g : ℝ) = z := rationalSpend_cast G g
  have hn : rationalSpend G g ≠ 0 := by
    intro hn
    rw [hn,Rat.cast_zero] at he
    exact hz.ne' he.symm
  let a : PackingCosts := ⟨p,m,hn⟩
  have hin : p.word = input := by simp only [PackingInput.word,PackingInput.tail,input,p,List.append_assoc]
  have hArgs := Machine.runs_pairOutput _ _ p.word _ _ hRun
    (Machine.runs_pairOutput _ _ _ _ _ (PackingInput.spend.runs p) (Machine.runs_identityWord p.word))
  by_cases hM : (1-(smallA h : ℝ))*z < G.packingMST D
  · have hc : (1-smallA h)*rationalSpend G g < m := by
      apply (Rat.cast_lt (K := ℝ)).mp
      push_cast
      rw [he,hm]
      exact hM
    have hb := (sufficientMST h).runs a
    change (sufficientMST h).machine.runs (packingCostsWord a) [decide ((1-smallA h)*rationalSpend G g < m)] at hb
    rw [decide_eq_true hc] at hb
    have hx : (Machine.terminalPacking h).runs input [] := by
      rw [← hin]
      exact Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_chooseQuery _ _ _ hb (fun _ =>
        Machine.runs_constantWord (packingCostsWord a) []) (by simp))
    exact Or.inl ⟨hx,hM,G.terminal_packing_bounds hh hh' hD hz hpot hM⟩
  · have hLow : (m : ℝ) ≤ (1-(smallA h : ℝ))*z := hm.symm ▸ le_of_not_gt hM
    have hc : ¬ (1-smallA h)*rationalSpend G g < m := by
      intro hq
      have hh := (Rat.cast_lt (K := ℝ)).mpr hq
      push_cast at hh
      rw [he] at hh
      exact hLow.not_gt hh
    have hb := (sufficientMST h).runs a
    change (sufficientMST h).machine.runs (packingCostsWord a) [decide ((1-smallA h)*rationalSpend G g < m)] at hb
    rw [decide_eq_false hc] at hb
    have hExec (w : Word) (hW : (cheapRequest h).runs (packingCostsWord a) w) :
        (Machine.terminalPacking h).runs input w := by
      rw [← hin]
      exact Machine.runs_compose _ _ _ _ _ hArgs (Machine.runs_chooseQuery _ _ _ hb (by simp) (fun _ => hW))
    rcases runs_cheapRequest h hh hh' a hctx hD hm hm₀ hpot hLow with ⟨H,hH,hF,hC⟩ | ⟨w,hw,hv⟩
    · exact Or.inr (Or.inl ⟨H,hExec _ hH,hF,hC⟩)
    · exact Or.inr (Or.inr ⟨w,hExec _ hw,hv⟩)

theorem terminal_packing (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (r : V G) (D : Arcs G),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g ++ natWord r.val ++ G.arcsWord D
      G.context x → G.packing r D → G.potential h D ≤ (2 + (nu h : ℝ))*z →
        ((1 - (smallA h : ℝ))*z < G.packingMST D ∧ G.packingMST D ≤ 101/100*z ∧
          G.arcPrice D ≤ (2 + (epsilon h : ℝ))*z ∧
          G.arcPrice D - 2*G.packingMST D ≤ 3*(smallA h : ℝ)*z) ∨
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*z) ∨
        ∃ v, M.runs input (true :: v) ∧ G.thinViolation h x v := by
  refine ⟨Machine.terminalPacking h,?_⟩
  intro G g r D x z input hctx hD hpot
  exact (Machine.runs_terminalPacking h hh hh' G g r D hctx hD hpot).imp And.right id

end WeightedECSS
