module

public import Solution.Optimization.RootedLP
public import Solution.Optimization.LPAppend
public import Solution.Optimization.TwoTermEquation
public import Solution.Graph.BidirectedIndex
import Solution.Frontier.PartitionCuts
import Solution.Normalization.Benchmarks
import Mathlib.Tactic

/-! A boxed cut optimum is the minimum rooted flow program with the two
capacities of each physical edge constrained to agree. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph

structure BoxedInput where
  G : Graph
  d : Guide G
  hN : 0 < G.n
  feasible : G.feasible univ

namespace BoxedInput
variable (a : BoxedInput)

@[reducible, expose] def network : RootedPurchaseNetwork where
  n := a.G.n
  m := a.G.m+a.G.m
  tail i := let j := a.G.bidirectedArc i; if j.2 then (a.G.ends j.1).2 else (a.G.ends j.1).1
  head i := let j := a.G.bidirectedArc i; if j.2 then (a.G.ends j.1).1 else (a.G.ends j.1).2
  root := ⟨0,a.hN⟩
  demand := 2
  enabled _ := true
  price i := a.d (a.G.bidirectedArc i).1

@[expose] def liftGuide (g : Guide a.G) : Fin a.network.m → ℚ := g ∘ Prod.fst ∘ a.G.bidirectedArc

lemma mass_lift (g : Guide a.G) (U : Shore a.G) :
    ((directedCutValue a.network.tail a.network.head (a.liftGuide g) U : ℚ) : ℝ) =
      a.G.mass (realPoint g) (a.G.cut univ U) := by
  unfold directedCutValue mass
  rw [Fin.sum_univ_add,Rat.cast_add,Rat.cast_sum,Rat.cast_sum,← sum_add_distrib]
  rw [show (∑ e ∈ a.G.cut univ U,realPoint g e) =
      ∑ e : E a.G, if e ∈ a.G.cut univ U then realPoint g e else 0 from by
    have H := sum_filter (s := (univ : Edges a.G)) (fun e => e ∈ a.G.cut univ U) (realPoint g)
    have he : (univ : Edges a.G).filter (fun e => e ∈ a.G.cut univ U) = a.G.cut univ U := by ext e; simp
    rw [he] at H
    exact H]
  apply sum_congr rfl
  intro e _
  simp only [network,liftGuide,Function.comp_apply,Graph.bidirectedArc_castAdd,Graph.bidirectedArc_natAdd,
    Bool.false_eq_true,ite_true,ite_false,Rat.cast_zero,Graph.mem_cut_iff,mem_univ,true_and]
  by_cases hn : (a.G.ends e).1 ∈ U <;> by_cases hm : (a.G.ends e).2 ∈ U <;> simp [hn,hm,realPoint]

lemma lifted_boxed (g : Guide a.G) : a.network.feasible (a.liftGuide g) ↔ a.G.boxed (realPoint g) := by
  refine ⟨?_,?_⟩
  · intro h
    refine ⟨fun e => ?_,fun U hU => ?_⟩
    · have hp := h.1 (e.castAdd a.G.m)
      change 0 ≤ a.liftGuide g (e.castAdd a.G.m) ∧ a.liftGuide g (e.castAdd a.G.m) ≤ 1 at hp
      simp only [liftGuide,Function.comp_apply,Graph.bidirectedArc_castAdd] at hp
      change 0 ≤ (g e : ℝ) ∧ (g e : ℝ) ≤ 1
      exact ⟨Rat.cast_nonneg.mpr hp.1,by exact_mod_cast hp.2⟩
    · by_cases hr : a.network.root ∈ U
      · have hb : (univ \ U).Nonempty := sdiff_nonempty.mpr (fun he => hU.2 (eq_univ_of_forall (fun v => he (mem_univ v))))
        have hCut := h.2 (univ \ U) hb (fun he => (mem_sdiff.mp he).2 hr)
        have hReal := (Rat.cast_le (K := ℝ)).mpr hCut
        rw [a.mass_lift g,Frontier.cut_complement] at hReal
        exact hReal
      · have hReal := (Rat.cast_le (K := ℝ)).mpr (h.2 U hU.1 hr)
        rwa [a.mass_lift g] at hReal
  · intro h
    refine ⟨fun i => ?_,fun U hn hr => ?_⟩
    · change 0 ≤ g (a.G.bidirectedArc i).1 ∧ g (a.G.bidirectedArc i).1 ≤ 1
      have hB := h.1 (a.G.bidirectedArc i).1
      exact ⟨Rat.cast_nonneg.mp hB.1,by exact_mod_cast (show (g (a.G.bidirectedArc i).1 : ℝ) ≤ 1 from hB.2)⟩
    · have hU : a.G.proper U := ⟨hn,fun he => hr (he.symm ▸ mem_univ _)⟩
      apply (Rat.cast_le (K := ℝ)).mp
      rw [a.mass_lift g]
      exact h.2 U hU

@[expose] def firstColumn (e : E a.G) : Fin a.network.lp.1.length :=
  (e.castAdd a.G.m).castLE a.network.capacityColumns_le

@[expose] def reverseColumn (e : E a.G) : Fin a.network.lp.1.length :=
  (e.natAdd a.G.m).castLE a.network.capacityColumns_le

private lemma columns_ne (e : E a.G) : a.firstColumn e ≠ a.reverseColumn e := by
  intro h
  have he := congrArg Fin.val h
  have hl := e.isLt
  change e.val = a.G.m+e.val at he
  omega

@[expose] def equalityRows : List (ℚ × List ℚ) :=
  (List.finRange a.G.m).flatMap fun e => twoTermEquation (a.firstColumn e) (a.reverseColumn e) 1 (-1) 0

@[reducible, expose] def lp : RationalLP := a.network.lp.appendRows a.equalityRows

private lemma rect : ∀ row ∈ a.lp.2, row.2.length = a.lp.1.length := by
  apply RationalLP.appendRows_rectangular _ _ a.network.lp_rectangular
  intro row h
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp h
  exact twoTermEquation_rectangular _ _ _ _ _ _ he

@[expose] def project (point : List ℚ) : Guide a.G := fun e => point[e.val]?.getD 0

lemma projection {p : List ℚ} (hp : a.lp.feasible p) :
    a.network.lp.feasible p ∧ (∀ i : Fin a.network.m, p[i.val]?.getD 0 = a.liftGuide (a.project p) i) := by
  obtain ⟨hNet,hRows⟩ := (RationalLP.appendRows_feasible _ _ _).mp hp
  refine ⟨hNet,fun i => ?_⟩
  refine Fin.addCases ?_ ?_ i
  · intro e
    simp [project,liftGuide]
  · intro e
    have h := (twoTermEquation_holds_iff (a.firstColumn e) (a.reverseColumn e)
      (a.columns_ne e) 1 (-1) 0 p hNet.1).mp
      (fun r hr => hRows r (List.mem_flatMap.mpr ⟨e,List.mem_finRange e,hr⟩))
    change (1 : ℚ)*p[e.val]?.getD 0 + (-1)*p[a.G.m+e.val]?.getD 0 = 0 at h
    simp only [liftGuide,project,Function.comp_apply,Graph.bidirectedArc_natAdd]
    change p[a.G.m+e.val]?.getD 0 = p[e.val]?.getD 0
    linarith

lemma guide_boxed {p : List ℚ} (hp : a.lp.feasible p) : a.G.boxed (realPoint (a.project p)) :=
  (a.lifted_boxed _).mp ((a.network.lp_feasible_iff _).mpr ⟨p,(a.projection hp).1,(a.projection hp).2⟩)

lemma guide_lift (g : Guide a.G) (hg : a.G.boxed (realPoint g)) :
    ∃ p, a.lp.feasible p ∧ a.project p = g := by
  obtain ⟨p,hp,hEq⟩ := (a.network.lp_feasible_iff _).mp ((a.lifted_boxed _).mpr hg)
  refine ⟨p,(RationalLP.appendRows_feasible _ _ _).mpr ⟨hp,?_⟩,?_⟩
  · intro r hr
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hr
    apply (twoTermEquation_holds_iff _ _ (a.columns_ne e) 1 (-1) 0 p hp.1).mpr _ r he
    have hFirst := hEq (e.castAdd a.G.m)
    have hRev := hEq (e.natAdd a.G.m)
    simp only [liftGuide,Function.comp_apply,Graph.bidirectedArc_castAdd,Graph.bidirectedArc_natAdd] at hFirst hRev
    change p[e.val]?.getD 0 = g e at hFirst
    change p[a.G.m+e.val]?.getD 0 = g e at hRev
    change 1*p[e.val]?.getD 0 + (-1)*p[a.G.m+e.val]?.getD 0 = 0
    rw [hFirst,hRev]
    ring
  · funext e
    simpa [project,liftGuide] using hEq (e.castAdd a.G.m)

private lemma objective {p : List ℚ} (hp : a.lp.feasible p) :
    lpDot a.lp.1 p = -2 * ∑ e, a.d e * a.project p e := by
  change lpDot a.network.lp.1 p = _
  rw [a.network.lp_price (a.projection hp).1]
  simp only [(a.projection hp).2,liftGuide,Function.comp_apply,network]
  rw [Fin.sum_univ_add]
  simp only [Graph.bidirectedArc_castAdd,Graph.bidirectedArc_natAdd]
  ring

theorem optimize :
    ∃ p, Machine.optimizeLinearProgram.runs a.lp.word (p.flatMap ratWord) ∧ a.G.m ≤ p.length ∧
      a.G.boxed (realPoint (a.project p)) ∧ ∀ g, a.G.boxed (realPoint g) →
        a.G.dot a.d (realPoint (a.project p)) ≤ a.G.dot a.d (realPoint g) := by
  have hu : a.G.boxed (realPoint (fun _ => 1)) := by
    refine ⟨fun _ => by simp [realPoint],fun S hS => ?_⟩
    have h := a.feasible S hS
    simpa [mass,realPoint] using (show (2 : ℝ) ≤ (a.G.cut univ S).card by exact_mod_cast h)
  obtain ⟨p,hp,_,hRun⟩ := Machine.runs_optimizeLinearProgram a.lp a.rect
    (a.network.lp.appendRows_bounded _ a.network.lp_bounded) (by obtain ⟨p,hp,_⟩ := a.guide_lift _ hu; exact ⟨p,hp⟩)
  have hLe : a.G.m ≤ p.length := by
    have h₁ := (a.projection hp.1).1.1
    have h₂ := a.network.capacityColumns_le
    change a.G.m+a.G.m ≤ a.network.lp.1.length at h₂
    omega
  refine ⟨p,hRun,hLe,a.guide_boxed hp.1,fun g hg => ?_⟩
  obtain ⟨r,hr,hEq⟩ := a.guide_lift g hg
  have h := hp.2 r hr
  rw [a.objective hr,a.objective hp.1,hEq] at h
  have hCompare : (∑ e, a.d e * a.project p e) ≤ ∑ e, a.d e * g e := by linarith
  unfold Graph.dot realPoint
  exact_mod_cast hCompare

end BoxedInput
end WeightedECSS.Assembly
