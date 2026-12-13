module

public import Solution.Ascending.FinalCoverage
public import Solution.Ascending.ReserveCost
public import Solution.Machines.Framing
import all Solution.Exchanges.InitialPacking
import Solution.Exchanges.MoveFaceEncoding
import Solution.Flow.EnteringArcs
import Solution.Machines.MaskOperations
import Solution.Optimization.RootedSpanningMachine
import Solution.Optimization.RationalQueries
import Solution.Graph.QueryOperations
import Solution.Graph.RepriceEncoding
import Solution.Parameters
import Mathlib.Tactic

/-! Install the purchased connected set at zero additional price, then buy a minimum rooted repair on the reserve. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

private structure Repair where
  G : Graph
  d : Guide G
  g : Guide G
  B : Edges G
  R : Edges G
  hn : 0 < G.n
  hd : ∀ e, 0 ≤ d e
  hg : ∀ e, 0 ≤ g e
  conn : ∀ u v, G.joined B u v
  disj : Disjoint B R
  cover : ∀ S f, G.cut B S = {f} → rho ≤ ∑ e ∈ G.cut R S, g e

private def Repair.word (x : Repair) : Word :=
  frameWord (graphWord x.G) (frameWord (guideWord x.d) (frameWord (setWord x.B) (setWord x.R)))

private def Repair.priceGraph (x : Repair) : Graph := x.G.reprice x.d x.hd

private def Repair.root (x : Repair) : V x.G := ⟨0,x.hn⟩

private def Repair.network (x : Repair) : RootedPurchaseNetwork :=
  x.priceGraph.bidirectedPurchase x.root (x.B ∪ x.R) x.R

private def repairNetwork : WordQuery Repair.word (fun x => x.network.word) :=
  let raw := WordQuery.id Repair.word
  let price : WordQuery Repair.word (fun x => vectorWord x.d) := raw.right.left.castOutput fun x => by
    simp only [guideWord,vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]
  let graph := (raw.left.pair price).mapOutput Machine.repriceGraph (fun x => Machine.runs_repriceGraph x.G x.d x.hd)
  let allowed := raw.right.right.left.unionMask raw.right.right.right
  (graph.pair (allowed.pair raw.right.right.right)).mapOutput Machine.encodeBidirectedPurchase
    (fun x => Machine.runs_encodeBidirectedPurchase x.priceGraph x.hn (x.B ∪ x.R) x.R)

private def Repair.weight (x : Repair) (e : E x.G) : ℚ :=
  if e ∈ x.B then 1 else if e ∈ x.R then min 1 (x.g e / rho) else 0

private theorem Repair.weight_nonneg (x : Repair) (e : E x.G) : 0 ≤ x.weight e := by
  unfold weight
  split
  · norm_num
  · split
    · exact le_min (by norm_num) (div_nonneg (x.hg e) rho_pos.le)
    · rfl

private theorem Repair.weight_cover (x : Repair) (S : Shore x.G) (hS : x.G.proper S) :
    2 ≤ ∑ e ∈ x.G.cut univ S, x.weight e := by
  let Q := x.G.cut x.B S
  let R := x.G.cut x.R S
  have hQ : Q.Nonempty := by
    obtain ⟨u,hu⟩ := hS.1
    obtain ⟨v,hv⟩ := not_forall.mp (show ¬ ∀ v, v ∈ S from fun h => hS.2 (eq_univ_of_forall h))
    exact x.conn u v S ⟨hu,hv⟩
  have hQ' : Q ⊆ x.G.cut univ S := x.G.cut_mono (subset_univ _) _
  have hR' : R ⊆ x.G.cut univ S := x.G.cut_mono (subset_univ _) _
  have hOnQ : (∑ e ∈ Q, x.weight e) = Q.card := by
    have he : ∀ e ∈ Q, x.weight e = 1 := fun e he => ite_eq_left ((x.G.mem_cut_iff _ _ _).mp he).1
    simp only [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  by_cases h : 2 ≤ Q.card
  · have hc : (2 : ℚ) ≤ Q.card := by exact_mod_cast h
    exact hc.trans (hOnQ ▸ sum_le_sum_of_subset_of_nonneg hQ' (fun e _ _ => x.weight_nonneg e))
  · have hOne : Q.card = 1 := by have := card_pos.mpr hQ; omega
    obtain ⟨f,hf⟩ := card_eq_one.mp hOne
    have hMass := x.cover S f hf
    have hRwt (e : E x.G) (he : e ∈ R) : x.weight e = min 1 (x.g e / rho) := by
      have heR := (x.G.mem_cut_iff _ _ _).mp he |>.1
      have hn : e ∉ x.B := fun heB => disjoint_left.mp x.disj heB heR
      simp only [Repair.weight,heR,ite_true,hn,ite_false]
    have hOneR : 1 ≤ ∑ e ∈ R, x.weight e := by
      by_cases hBig : ∃ e ∈ R, 1 ≤ x.g e / rho
      · obtain ⟨e,he,h⟩ := hBig
        rw [← min_eq_left h,← hRwt e he]
        exact single_le_sum (fun e' _ => x.weight_nonneg e') he
      · calc
          1 = rho / rho := (div_self rho_pos.ne').symm
          _ ≤ (∑ e ∈ R, x.g e) / rho := div_le_div_of_nonneg_right hMass rho_pos.le
          _ = ∑ e ∈ R, x.weight e := by
            rw [sum_div]
            apply sum_congr rfl
            intro e he
            rw [hRwt e he,min_eq_right (le_of_not_ge (fun h => hBig ⟨e,he,h⟩))]
    have hDis : Disjoint Q R := x.disj.mono (filter_subset _ _) (filter_subset _ _)
    have hSum := sum_le_sum_of_subset_of_nonneg (union_subset hQ' hR') (f := x.weight) (fun e _ _ => x.weight_nonneg e)
    rw [sum_union hDis,hOnQ,hOne,Nat.cast_one] at hSum
    linarith only [hSum,hOneR]

private theorem Repair.weight_feasible (x : Repair) : x.network.feasible (fun i => x.weight (x.G.bidirectedArc i).1) := by
  refine ⟨?_,?_⟩
  · intro i
    let e := (x.G.bidirectedArc i).1
    refine ⟨x.weight_nonneg e,?_⟩
    change x.weight e ≤ if decide (e ∈ x.B ∪ x.R) then 1 else 0
    by_cases hB : e ∈ x.B <;> by_cases hR : e ∈ x.R <;> simp [Repair.weight,hB,hR,min_le_left]
  · intro S hS hr
    change (2 : ℚ) ≤ directedCutValue (fun i => (x.G.arcEnds (x.G.bidirectedArc i)).1)
      (fun i => (x.G.arcEnds (x.G.bidirectedArc i)).2) (fun i => x.weight (x.G.bidirectedArc i).1) S
    have hSum : directedCutValue (fun i => (x.G.arcEnds (x.G.bidirectedArc i)).1)
        (fun i => (x.G.arcEnds (x.G.bidirectedArc i)).2) (fun i => x.weight (x.G.bidirectedArc i).1) S =
        directedCutValue (fun a => (x.G.arcEnds a).1) (fun a => (x.G.arcEnds a).2) (fun a => x.weight a.1) S := by
      unfold directedCutValue
      exact Fintype.sum_equiv x.G.bidirectedArc _ _ (fun _ => rfl)
    rw [hSum,directedCutValue_of_edge_caps x.G x.weight (S : Shore x.G)]
    exact x.weight_cover S ⟨hS,fun h => hr (h.symm ▸ mem_univ x.root)⟩

private theorem Repair.fractional_cost (x : Repair) :
    (∑ i, x.network.price i * x.weight (x.G.bidirectedArc i).1) ≤ 2*(∑ e ∈ x.R, x.d e * x.g e)/rho := by
  have he : (∑ i, x.network.price i * x.weight (x.G.bidirectedArc i).1) =
      ∑ a : Arc x.G, if a.1 ∈ x.R then x.d a.1 * x.weight a.1 else 0 := by
    apply Fintype.sum_equiv x.G.bidirectedArc
    intro a
    change (if (x.G.bidirectedArc a).1 ∈ x.R then x.d (x.G.bidirectedArc a).1 else 0) * _ = _
    split <;> simp [*]
  rw [he,Fintype.sum_prod_type]
  have h : (∑ e : E x.G, ∑ _ : Bool, if e ∈ x.R then x.d e * x.weight e else 0) = 2 * ∑ e ∈ x.R, x.d e * x.weight e := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,← sum_filter]
    rw [show (univ : Edges x.G).filter (· ∈ x.R) = x.R by ext e; simp]
  rw [h]
  have hCost : (∑ e ∈ x.R, x.d e * x.weight e) ≤ ∑ e ∈ x.R, x.d e * x.g e / rho := by
    apply sum_le_sum
    intro e he
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by simp only [Repair.weight,(show e ∉ x.B from fun hb => disjoint_left.mp x.disj hb he),he,ite_false,ite_true,min_le_right]) (x.hd e)
  rw [← sum_div] at hCost
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hCost (by norm_num)

private theorem Repair.project_feasible (x : Repair) {p : Fin x.network.m → ℚ} (hp : x.network.feasible p)
    (hb : ∀ i, p i = 0 ∨ p i = 1) : x.G.feasible (x.G.proj (x.G.packingSupport p)) := by
  let D := x.G.packingSupport p
  have hValue : (fun a : Arc x.G => p (x.G.bidirectedArc.symm a)) =
      fun a => if a ∈ D then 1 else 0 := by
    funext a
    rcases hb (x.G.bidirectedArc.symm a) with h | h <;> simp [D,packingSupport,h]
  have hcut (S : Shore x.G) (hs : S.Nonempty) (hx : x.root ∉ S) : 2 ≤ (enteringArcs x.G D S).card := by
    have h := hp.2 S hs hx
    have he : directedCutValue x.network.tail x.network.head p S = ((enteringArcs x.G D S).card : ℚ) := by
      rw [← directedCutValue_incidence x.G,← hValue]
      unfold directedCutValue
      exact Fintype.sum_equiv x.G.bidirectedArc _ _ (fun i => by
        simp only [Equiv.symm_apply_apply]
        rfl)
    rw [he] at h
    have hh : (2 : ℚ) ≤ (enteringArcs x.G D S).card := h
    exact_mod_cast hh
  intro S hs
  by_cases hr : x.root ∈ S
  · have he : x.G.cut (x.G.proj D) Sᶜ = x.G.cut (x.G.proj D) S := by
      ext e; simp only [x.G.mem_cut_iff,mem_compl]; tauto
    have hne : Sᶜ.Nonempty := nonempty_iff_ne_empty.mpr fun h => hs.2 ((compl_eq_empty_iff S).mp h)
    rw [← he]
    exact (hcut Sᶜ hne (by simp [hr])).trans (x.G.projection_cut_bound D Sᶜ)
  · exact (hcut S hs.1 hr).trans (x.G.projection_cut_bound D S)

private theorem Repair.project_subset (x : Repair) {p : Fin x.network.m → ℚ} (hp : x.network.feasible p) :
    x.G.proj (x.G.packingSupport p) ⊆ x.B ∪ x.R := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have ha' : 0 < p (x.G.bidirectedArc.symm a) := (mem_filter.mp ha).2
  by_contra hn
  have hp' := (hp.1 (x.G.bidirectedArc.symm a)).2
  change p (x.G.bidirectedArc.symm a) ≤
    if decide ((x.G.bidirectedArc (x.G.bidirectedArc.symm a)).1 ∈ x.B ∪ x.R) then 1 else 0 at hp'
  simp only [Equiv.apply_symm_apply,hn,decide_false,Bool.false_eq_true,ite_false] at hp'
  exact (not_lt_of_ge hp') ha'

private theorem Repair.project_cost (x : Repair) {p : Fin x.network.m → ℚ} (hp : x.network.feasible p)
    (hb : ∀ i, p i = 0 ∨ p i = 1) :
    x.G.cost x.d (x.G.proj (x.G.packingSupport p) \ x.B) ≤ ∑ i, x.network.price i * p i := by
  let D := x.G.packingSupport p
  let w (e : E x.G) := if e ∈ x.R then x.d e else 0
  have hw (e : E x.G) : 0 ≤ w e := by unfold w; split <;> simp [x.hd e]
  have hEq : x.G.cost x.d (x.G.proj D \ x.B) = ∑ e ∈ x.G.proj D, w e := by
    rw [Graph.cost,show (∑ e ∈ x.G.proj D, w e) = ∑ e ∈ (x.G.proj D).filter (· ∈ x.R), x.d e from (sum_filter _ _).symm]
    congr 1
    ext e
    simp only [mem_sdiff,mem_filter]
    exact and_congr_right (fun he => ⟨fun h => (mem_union.mp (x.project_subset hp he)).resolve_left h,fun h hB => disjoint_left.mp x.disj hB h⟩)
  have hSum : (∑ i, x.network.price i * p i) = ∑ a ∈ D, w a.1 := by
    rw [show D = univ.filter (fun a => 0 < p (x.G.bidirectedArc.symm a)) from rfl,sum_filter]
    apply Fintype.sum_equiv x.G.bidirectedArc
    intro i
    change w (x.G.bidirectedArc i).1 * p i =
      if 0 < p (x.G.bidirectedArc.symm (x.G.bidirectedArc i)) then w (x.G.bidirectedArc i).1 else 0
    rw [Equiv.symm_apply_apply]
    rcases hb i with h | h <;> simp [h]
  rw [hEq,hSum]
  exact sum_image_le_of_nonneg fun e _ => hw e

private def repairMask (x : Repair) (p : Fin x.network.m → ℚ) : Edges x.G := x.B ∪ x.G.proj (x.G.packingSupport p)

private def repairMachine : Machine :=
  let raw := WordQuery.id Repair.word
  let n := raw.left.edgeTicks (G := Repair.G)
  let purchase := repairNetwork.machine.compose Machine.minimumRootedPurchase
  let extra := (n.machine.pairOutput purchase).compose Machine.projectArcs
  (raw.right.right.left.machine.pairOutput extra).compose (Machine.zipMasks (· || ·))

private theorem repairMachine_runs (x : Repair) : ∃ H, repairMachine.runs x.word (setWord H) ∧ x.G.feasible H ∧ x.B ⊆ H ∧
    x.G.cost x.d H ≤ x.G.cost x.d x.B + 2*(∑ e ∈ x.R, x.d e * x.g e)/rho := by
  obtain ⟨p,hp,hb,hMin,hRun⟩ := Machine.runs_minimumRootedPurchase x.network ⟨_,x.weight_feasible⟩
  let D := x.G.packingSupport p
  have hOut : x.G.arcsWord D = List.ofFn (fun a => decide (0 < p a)) := by
    rw [arcsWord_ofFn]
    apply congrArg List.ofFn
    funext a
    exact decide_eq_decide.mpr (by simp [D,packingSupport])
  rw [← hOut] at hRun
  have hInput := repairNetwork.runs x
  let raw := WordQuery.id Repair.word
  have hExtra := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    ((raw.left.edgeTicks (G := Repair.G)).runs x) (Machine.runs_compose _ _ _ _ _ hInput hRun))
    (Machine.runs_projectArcs x.G D)
  have hUnion := Machine.runs_zipMasks (· || ·) (setWord x.B) (setWord (x.G.proj D)) (by simp [setWord])
  rw [zipMasks_setWord _ _ _ (x.B ∪ x.G.proj D) (by simp [Bool.decide_or])] at hUnion
  have hRun' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ (raw.right.right.left.runs x) hExtra) hUnion
  refine ⟨repairMask x p,hRun',fun S hS => (x.project_feasible hp hb S hS).trans (card_le_card (x.G.cut_mono subset_union_right S)),subset_union_left,?_⟩
  have hc := (x.project_cost hp hb).trans ((hMin _ x.weight_feasible).trans x.fractional_cost)
  have hset : repairMask x p = x.B ∪ ((x.G.proj D) \ x.B) := by ext e; simp [repairMask,D]
  have hDis : Disjoint x.B (x.G.proj D \ x.B) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [hset,Graph.cost,sum_union hDis]
  exact add_le_add_right hc _

theorem reserve_repair : ∃ M : Machine, ∀ (G : Graph) (d g : Guide G) (B R : Edges G), 0 < G.n →
    (∀ e, 0 ≤ d e) → (∀ e, 0 ≤ g e) → (∀ u v, G.joined B u v) → Disjoint B R →
    (∀ S f, G.cut B S = {f} → rho ≤ ∑ e ∈ G.cut R S, g e) →
    ∃ H, M.runs (frameWord (graphWord G) (frameWord (guideWord d) (frameWord (setWord B) (setWord R)))) (setWord H) ∧
      G.feasible H ∧ B ⊆ H ∧ G.cost d H ≤ G.cost d B + 2*(∑ e ∈ R, d e * g e)/rho :=
  ⟨repairMachine,fun G d g B R hn hd hg hJ hDis hCut => repairMachine_runs ⟨G,d,g,B,R,hn,hd,hg,hJ,hDis,hCut⟩⟩

end WeightedECSS.Graph
