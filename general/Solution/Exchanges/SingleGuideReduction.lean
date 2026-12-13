module

public import Solution.Exchanges.RepriceSearch
import Solution.Graph.Connectivity
import Solution.Graph.FreeEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Optimization.RootedSpanningMachine
import Mathlib.Tactic

/-! Start repricing at the minimum packing, with direct answers for degenerate guides. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

structure GuideInput where
  G : Graph
  g : Guide G

@[expose] def GuideInput.word (a : GuideInput) : Word := graphWord a.G ++ guideWord a.g

def GuideInput.graph : WordQuery GuideInput.word (fun a => graphWord a.G) :=
  ⟨Machine.graphPrefix,fun a => Machine.runs_graphPrefix a.G (guideWord a.g)⟩

def GuideInput.guide : WordQuery GuideInput.word (fun a => guideWord a.g) :=
  ⟨Machine.graphGuide,fun a => by simpa only [GuideInput.word,List.append_nil] using Machine.runs_graphGuide a.G a.g []⟩

def GuideInput.spend : WordQuery GuideInput.word (fun a => ratWord (rationalSpend a.G a.g)) :=
  (GuideInput.graph.pair GuideInput.guide).mapOutput Machine.graphSpend fun a => Machine.runs_graphSpend a.G a.g

private def prepareInitial : Machine :=
  let zero := Machine.constantWord (natWord 0)
  let D := (GuideInput.graph.machine.pairOutput zero).compose Machine.minimumPacking
  Machine.identityWord.concatOutput (zero.concatOutput D)

private theorem runs_prepareInitial (a : GuideInput) (hn : 0 < a.G.n) (hf : a.G.feasible univ) :
    ∃ D : Arcs a.G, prepareInitial.runs a.word ((⟨a.G,a.g,⟨0,hn⟩,D⟩ : PackingInput).word) ∧
      a.G.packing ⟨0,hn⟩ D ∧ ∀ Y, a.G.packing ⟨0,hn⟩ Y → a.G.arcPrice D ≤ a.G.arcPrice Y := by
  obtain ⟨D,hM,hD,hMin⟩ := Machine.runs_minimumPacking a.G ⟨0,hn⟩ hf
  have hr := Machine.runs_constantWord a.word (natWord 0)
  have ha := Machine.runs_pairOutput _ _ a.word _ _ (GuideInput.graph.runs a) hr
  have hs := Machine.runs_compose _ _ _ _ _ ha hM
  have h := Machine.runs_concatOutput _ _ a.word _ _ (Machine.runs_identityWord a.word)
    (Machine.runs_concatOutput _ _ a.word _ _ hr hs)
  exact ⟨D,by simpa only [prepareInitial,GuideInput.word,PackingInput.word,PackingInput.tail,List.append_assoc] using h,hD,hMin⟩

private def packIsHigh (h : ℚ) : WordQuery PackingInput.word (fun a =>
    [decide ((2-epsilon h)*rationalSpend a.G a.g < a.G.arcSpend a.D)]) :=
  ((WordQuery.const PackingInput.word (ratWord (2-epsilon h))).mulRat PackingInput.spend).lessRat PackingInput.arcCost

private def buyProjection : Machine :=
  let mask := (PackingInput.width.machine.pairOutput PackingInput.arcs.machine).compose Machine.projectArcs
  (Machine.constantWord [false]).concatOutput mask

private theorem runs_buyProjection (a : PackingInput) :
    buyProjection.runs a.word (false :: setWord (a.G.proj a.D)) := by
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ (PackingInput.width.runs a)
    (PackingInput.arcs.runs a)) (Machine.runs_projectArcs a.G a.D)
  exact Machine.runs_concatOutput _ _ a.word _ _ (Machine.runs_constantWord a.word [false]) h

private def acceptOrSearch (h : ℚ) : Machine := (packIsHigh h).machine.chooseQuery (Machine.repriceSearch h) buyProjection

private theorem runs_acceptOrSearch (a : PackingInput) (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (hctx : a.G.context (realPoint a.g)) (hD : a.G.packing a.r a.D)
    (hMin : ∀ Y, a.G.packing a.r Y → a.G.arcPrice a.D ≤ a.G.arcPrice Y) :
    RepriceAnswer (acceptOrSearch h) h a.G a.g a.word := by
  let bound := (2-(epsilon h : ℝ))*a.G.z (realPoint a.g)
  have hb := (packIsHigh h).runs a
  have he : decide ((2-epsilon h)*rationalSpend a.G a.g < a.G.arcSpend a.D) = decide (bound < a.G.arcPrice a.D) := by
    apply decide_eq_decide.mpr
    rw [← Rat.cast_lt (K := ℝ)]
    simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,rationalSpend_cast,a.G.arcSpend_cast,bound]
  rw [he] at hb
  by_cases hc : bound < a.G.arcPrice a.D
  · have hs := Machine.runs_repriceSearch a h hh hh' hctx hD hMin hc
    exact RepriceAnswer.transport (fun _ hm => Machine.runs_chooseQuery _ _ _ hb (fun _ => hm)
      (fun h => (of_decide_eq_false h hc).elim)) hs
  · exact Or.inl ⟨a.G.proj a.D,Machine.runs_chooseQuery _ _ _ hb
      (fun h => (hc (of_decide_eq_true h)).elim) (fun _ => runs_buyProjection a),
      a.G.packing_projection_feasible hD,(a.G.projection_price_le a.D).trans (le_of_not_gt hc)⟩

private def positiveReprice (h : ℚ) : Machine := prepareInitial.compose (acceptOrSearch h)

private theorem runs_positiveReprice (a : GuideInput) (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (hctx : a.G.context (realPoint a.g)) : RepriceAnswer (positiveReprice h) h a.G a.g a.word := by
  have hn : 0 < a.G.n := by have := hctx.1; omega
  obtain ⟨D,hPrep,hD,hMin⟩ := runs_prepareInitial a hn hctx.2.2.1
  exact RepriceAnswer.transport (fun _ h => Machine.runs_compose _ _ _ _ _ hPrep h)
    (runs_acceptOrSearch ⟨a.G,a.g,⟨0,hn⟩,D⟩ h hh hh' hctx hD hMin)

private theorem ordinary_spend_nonneg (G : Graph) {x : Point G} (hx : G.ordinary x) :
    0 ≤ G.z x := by
  unfold Graph.z Graph.spend
  exact sum_nonneg fun e _ => mul_nonneg (by exact_mod_cast G.nonneg e) (hx.1.1 e).1

private theorem free_feasible_at_zero (G : Graph) {x : Point G} (hx : G.ordinary x) (hz : G.z x = 0) :
    G.feasible G.free := by
  have hTerms : ∀ e : E G, (G.c e : ℝ)*x e = 0 := by
    have H := (sum_eq_zero_iff_of_nonneg (s := (univ : Edges G)) (f := fun e => (G.c e : ℝ)*x e)
      (fun e _ => mul_nonneg (by exact_mod_cast G.nonneg e) (hx.1.1 e).1)).mp hz
    exact fun e => H e (mem_univ _)
  have hZero : ∀ e, e ∉ G.free → x e = 0 := by
    intro e he
    have hc : G.c e ≠ 0 := fun h => he ((G.mem_free_iff e).mpr h)
    exact (mul_eq_zero.mp (hTerms e)).resolve_left (by exact_mod_cast hc)
  intro S hS
  have hb := hx.1.2 S hS
  have hset : (G.cut univ S).filter (· ∈ G.free) = G.cut G.free S := by
    ext e
    simp only [G.mem_cut_iff,mem_filter,mem_univ,true_and]
    tauto
  have he : G.mass x (G.cut univ S) = G.mass x (G.cut G.free S) := by
    simp only [Graph.mass]
    rw [← hset,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ G.free <;> simp [h,hZero]
  have hU : G.mass x (G.cut G.free S) ≤ ((G.cut G.free S).card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ G.cut G.free S, (1 : ℝ) := sum_le_sum (fun e _ => (hx.1.1 e).2)
      _ = _ := by simp
  rw [he] at hb
  exact_mod_cast hb.trans hU

private theorem free_feasible_small (G : Graph) (hn : G.n < 2) : G.feasible G.free := by
  intro S hS
  have hs : S ⊂ (univ : Shore G) := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hS.2⟩
  have hu : S.card < G.n := by simpa only [card_univ,Fintype.card_fin] using card_lt_card hs
  have hp := card_pos.mpr hS.1
  omega

private def trivialGuide : WordQuery GuideInput.word (fun a => [decide
    (a.G.n < 2) || !decide (0 < rationalSpend a.G a.g)]) :=
  let vertices : WordQuery GuideInput.word (fun a => List.replicate a.G.n true) :=
    GuideInput.graph.mapOutput Machine.takeUnaryPrefix fun a => by
      simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _
  let small := vertices.natValue.compareNat (WordQuery.const GuideInput.word (natWord 2))
  let positive := (WordQuery.const GuideInput.word (ratWord 0)).lessRat GuideInput.spend
  small.orBit positive.notBit

private def buyFree : Machine := (Machine.constantWord [false]).concatOutput Machine.graphFreeMask

def Machine.singleGuideReduction (h : ℚ) : Machine := trivialGuide.machine.chooseQuery buyFree (positiveReprice h)

theorem Machine.runs_singleGuideReduction (a : GuideInput) (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (_hn : 1 ≤ a.G.n) (hnormal : a.G.normal) (hf : a.G.feasible univ) (hx : a.G.ordinary (realPoint a.g)) :
    RepriceAnswer (Machine.singleGuideReduction h) h a.G a.g a.word := by
  let z := a.G.z (realPoint a.g)
  have hz : 0 ≤ z := ordinary_spend_nonneg a.G hx
  have hq : (rationalSpend a.G a.g : ℝ) = z := rationalSpend_cast _ _
  have hb := trivialGuide.runs a
  have hTest : (decide (a.G.n < 2) || !decide (0 < rationalSpend a.G a.g)) = decide (a.G.n < 2 ∨ z = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    have he : ¬ 0 < rationalSpend a.G a.g ↔ z = 0 := by
      rw [← Rat.cast_lt (K := ℝ),Rat.cast_zero,hq]
      exact ⟨fun h => le_antisymm (le_of_not_gt h) hz,fun h => h ▸ lt_irrefl _⟩
    rw [he]
  rw [hTest] at hb
  by_cases ht : a.G.n < 2 ∨ z = 0
  · have hF := ht.elim (free_feasible_small a.G) (free_feasible_at_zero a.G hx)
    have hFree : a.G.price a.G.free = 0 := sum_eq_zero fun e he => (a.G.mem_free_iff e).mp he
    have hε : epsilon h ≤ 2 := by
      rw [epsilon_eq_square]
      have hp := smallA_pos hh hh'
      have hA := smallA_le hh hh'
      have he := pow_le_pow_left₀ hp.le hA 2
      nlinarith only [he]
    have hε' : (epsilon h : ℝ) ≤ 2 := by exact_mod_cast hε
    refine Or.inl ⟨a.G.free,?_,hF,?_⟩
    · have hOut : buyFree.runs a.word (false :: setWord a.G.free) :=
        Machine.runs_concatOutput _ _ a.word _ _ (Machine.runs_constantWord a.word [false])
          (Machine.runs_graphFreeMask a.G (guideWord a.g))
      exact Machine.runs_chooseQuery _ _ _ hb (fun _ => hOut) (fun h => (of_decide_eq_false h ht).elim)
    · rw [hFree,Rat.cast_zero]
      exact mul_nonneg (sub_nonneg.mpr hε') hz
  · have hn : 2 ≤ a.G.n := Nat.le_of_not_gt (fun h => ht (Or.inl h))
    have hz' : 0 < z := lt_of_le_of_ne hz (fun h => ht (Or.inr h.symm))
    exact RepriceAnswer.transport (fun _ h => Machine.runs_chooseQuery _ _ _ hb
      (fun e => (ht (of_decide_eq_true e)).elim) (fun _ => h)) (runs_positiveReprice a h hh hh' ⟨hn,hnormal,hf,hx,hz'⟩)

theorem single_guide_reduction (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g
      1 ≤ G.n → G.normal → G.feasible univ → G.ordinary x →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*z) ∨
        (∃ w, M.runs input (true :: false :: w) ∧ G.thinViolation h x w) ∨
        ∃ d, M.runs input (true :: true :: guideWord d) ∧ G.admissible d ∧
          (1 - (h : ℝ))*z < G.mst d ∧ G.dot d x ≤ (1 + 2*(h : ℝ))*z :=
  ⟨Machine.singleGuideReduction h,fun G g => Machine.runs_singleGuideReduction ⟨G,g⟩ h hh hh'⟩

theorem repricing (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g
      G.context x →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*z) ∨
        (∃ w, M.runs input (true :: false :: w) ∧ G.thinViolation h x w) ∨
        ∃ d, M.runs input (true :: true :: guideWord d) ∧ G.admissible d ∧
          (1 - (h : ℝ))*z < G.mst d ∧ G.dot d x ≤ (1 + 2*(h : ℝ))*z :=
  ⟨Machine.singleGuideReduction h,fun G g hctx =>
    Machine.runs_singleGuideReduction ⟨G,g⟩ h hh hh' (show 1 ≤ G.n from Nat.le_trans (by decide) hctx.1)
      hctx.2.1 hctx.2.2.1 hctx.2.2.2.1⟩

end WeightedECSS
