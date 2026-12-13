module

public import Solution.Assembly.StatePool
public import Solution.Assembly.ExitAccounting
import Mathlib.Tactic

/-! Compare a good state against the stored states at its descendants.
The two constructions use the same local limit, which telescopes at
any frontier of the cluster. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

structure ComparisonData (a : AssemblyBase) where
  q : ℝ
  hq : 1 < q
  hg : q ≤ 2
  L : ℕ
  hL : 2 ≤ L
  spaced : a.G.spaced a.d q
  O : Edges a.G
  integral : a.G.integral O

namespace ComparisonData
variable {a : AssemblyBase} (c : ComparisonData a)

lemma root_mem (_ : ComparisonData a) : univ ∈ a.G.clusters a.d := a.G.root_cluster a.d a.hn (a.G.joined_univ_of_boxed a.boxed)

@[reducible, expose] def charge : ChargeData :=
  ⟨⟨a.G,a.d,a.hn,c.root_mem,a.hd,a.normal.2,
      Classical.choice (ThresholdTree.exists_tree a.hn (a.G.joined_univ_of_boxed a.boxed))⟩,
    c.q,c.hq,c.hg,c.spaced,c.L,c.hL,realPoint a.g,a.boxed,c.O,c.integral⟩

@[reducible, expose] def comparison : IntegralComparison :=
  ⟨a.G,a.d,realPoint a.g,c.O,c.integral.1,c.root_mem⟩

abbrev good (C : Shore a.G) : Prop := c.comparison.good C

@[expose] def witness (p : StatePool a) (F : Shore a.G) : Prop :=
  ∃ t ∈ p.table, t.cluster = F ∧ t.exits = a.G.cut c.O F ∧ (a.G.cost a.d t.bought : ℝ) ≤ c.charge.limit F

@[expose] def previous (p : StatePool a) (C : Shore a.G) : Prop :=
  ∀ F ∈ a.G.clusters a.d, F ⊂ C → 1 < F.card → c.good F → c.witness p F

variable (p : StatePool a) (k : a.Task)

lemma comparison_valid (hG : c.good k.val.cluster) (hN : 2 ≤ k.val.cluster.card)
    (hX : k.val.exits = a.G.cut c.O k.val.cluster) : (p.job k).valid := by
  change a.G.stateIndex a.d (realPoint a.g) k.val.cluster k.val.exits
  rw [hX]
  exact comparison_index k.property hN hG

lemma witnesses_in_table (hPrev : c.previous p k.val.cluster)
    (h : (p.job k).valid) {F : Shore a.G} (hC : F ∈ a.G.clusters a.d)
    (hSub : F ⊂ k.val.cluster) (hN : 1 < F.card) (hG : c.good F) :
    ∃ t ∈ (p.frontier k h).table, t.cluster = F ∧ t.exits = a.G.cut c.O F ∧ (a.G.cost a.d t.bought : ℝ) ≤ c.charge.limit F := by
  obtain ⟨t,ht,hCl,hE,hB⟩ := hPrev F hC hSub hN hG
  exact ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true (hCl.symm ▸ hSub)⟩,hCl,hE,hB⟩

lemma small_bound (hPrev : c.previous p k.val.cluster)
    (h : (p.job k).valid) (hGood : c.good k.val.cluster) (hX : k.val.exits = a.G.cut c.O k.val.cluster)
    (hSmall : (a.G.children a.d k.val.cluster).card ≤ c.L)
    (hChild : ∀ F ∈ a.G.children a.d k.val.cluster,c.good F) :
    let a' := p.frontier k h
    (LocalAssembly.bounded a' c.L).valid = true ∧
      (a.G.cost a.d (LocalAssembly.bounded a' c.L).bought : ℝ) ≤ c.charge.limit k.val.cluster := by
  let a' := p.frontier k h
  let F := a.G.children a.d k.val.cluster
  let B := c.O ∩ a.G.interCluster k.val.cluster F
  let x : CycleTrial := ⟨a',B⟩
  have P : Partition k.val.cluster F := x.partition
  have hAvail (D : Shore a.G) (hD : D ∈ F) (hN : 1 < D.card) :
      ∃ t ∈ a'.table,t.cluster = D ∧ t.exits = a.G.cut c.O D ∧
        (a.G.cost a.d t.bought : ℝ) ≤ c.charge.limit D :=
    c.witnesses_in_table p k hPrev h (x.member_cluster hD) (x.member_proper hD) hN (hChild D hD)
  have he (D : Shore a.G) (hD : D ∈ F) : (a.G.cut c.O D).card = 2 := by
    refine ((hChild D hD).resolve_left ?_).1
    intro he
    exact (x.member_proper hD).not_ge (he ▸ subset_univ _)
  have hSize : B.card ≤ c.L := (small_card c.charge P he).trans hSmall
  have hPurchase := x.comparison_purchase c.integral.1 hX rfl hGood hChild
    (fun D hD hn => by obtain ⟨t,ht,hCl,hE,_⟩ := hAvail D hD hn; exact ⟨t,ht,hCl,hE⟩)
  obtain ⟨hv,hCost⟩ := LocalAssembly.bounded_comparison a' c.L B hSize hPurchase
  let chosen (D : Shore a.G) : Option (State a.G) :=
    if h : ∃ t ∈ a'.table,t.cluster = D ∧ t.exits = a.G.cut c.O D ∧
      (a.G.cost a.d t.bought : ℝ) ≤ c.charge.limit D then some (Classical.choose h) else none
  let bound (D : Shore a.G) : ℚ := (chosen D).elim 0 (fun t => a.G.cost a.d t.bought)
  have hNon (D : Shore a.G) (_ : D ∈ F) : 0 ≤ bound D := by
    cases hEq : chosen D
    · simp [bound,hEq]
    · rename_i t
      rw [show bound D = a.G.cost a.d t.bought from by simp [bound,hEq]]
      exact sum_nonneg (fun e _ => a.hd e)
  have hUpper (D : Shore a.G) : (bound D : ℝ) ≤ c.charge.limit D := by
    unfold bound chosen
    split
    · rename_i h
      exact (Classical.choose_spec h).2.2.2
    · simpa only [Option.elim_none,Rat.cast_zero] using c.charge.limit_nonneg D
  have hSelect (D : Shore a.G) (hD : D ∈ F) (hn : 1 < D.card) :
      ∃ t ∈ x.table, a.G.canStop a'.C a'.X D t ∧ a.G.cost a.d t.bought ≤ bound D := by
    let hAvailD := hAvail D hD hn
    obtain ⟨ht,hCl,hE,_⟩ := Classical.choose_spec hAvailD
    let t := Classical.choose hAvailD
    have hm : t ∈ x.table := List.mem_filter.mpr ⟨ht,decide_eq_true (by rw [hCl,x.comparison_needs hX rfl hD,hE])⟩
    refine ⟨t,hm,?_ ,?_⟩
    · change a.G.canStop k.val.cluster k.val.exits D t
      rw [hX]
      exact comparison_can_stop c.integral.1 hGood (x.member_proper hD)
        (x.member_cluster hD) (hChild D hD) hCl hE
    · change a.G.cost a.d t.bought ≤ (chosen D).elim 0 (fun t => a.G.cost a.d t.bought)
      simp only [chosen,dite_eq_left hAvailD,Option.elim_some,t,le_refl]
  have hx := x.purchase_cost_le bound hNon hSelect
  have hR := (Rat.cast_le (K := ℝ)).mpr (hCost.trans hx)
  push_cast at hR
  change (a.G.cost a.d (LocalAssembly.bounded a' c.L).bought : ℝ) ≤
    (a.G.cost a.d B : ℝ) + ∑ D ∈ F, (bound D : ℝ) at hR
  have hSum := sum_le_sum (s := F) (fun D _ => hUpper D)
  have hLim := c.charge.limit_partition P
  have hPen := sum_nonneg (s := a.G.interCluster k.val.cluster F) (fun e _ => c.charge.penalty_nonneg e)
  change c.charge.limit k.val.cluster = (a.G.cost a.d B : ℝ) +
    ∑ e ∈ a.G.interCluster k.val.cluster F, c.charge.penalty e + ∑ D ∈ F,c.charge.limit D at hLim
  refine ⟨hv,?_⟩
  change (a.G.cost a.d (LocalAssembly.bounded a' c.L).bought : ℝ) ≤ c.charge.limit k.val.cluster
  linarith only [hR,hSum,hLim,hPen]

lemma frontier_bound (hPrev : c.previous p k.val.cluster)
    (h : (p.job k).valid) (hGood : c.good k.val.cluster) (hX : k.val.exits = a.G.cut c.O k.val.cluster)
    (hFlag : c.charge.flagged k.val.cluster) :
    let a' := p.frontier k h
    (LocalAssembly.frontierOffer a').valid = true ∧
      (a.G.cost a.d (LocalAssembly.frontierOffer a').bought : ℝ) ≤ c.charge.limit k.val.cluster := by
  let a' := p.frontier k h
  let C := k.val.cluster
  let F := c.comparison.firstGood C
  let B := c.O ∩ a.G.interCluster C F
  have hN : 2 ≤ C.card := h.2.1
  have P : Partition C F := c.comparison.firstGood_partition hN
  have hTwo : 2 ≤ F.card :=
    at_least_two_members P (a.G.cluster_nonempty k.property) (fun D hD => (mem_filter.mp (mem_filter.mp hD).1).2.1)
  have hAvail (D : Shore a.G) (hD : D ∈ c.comparison.admissible C) (hn : 1 < D.card) :
      ∃ t ∈ a'.table,t.cluster = D ∧ t.exits = a.G.cut c.O D ∧
        (a.G.cost a.d t.bought : ℝ) ≤ c.charge.limit D := by
    obtain ⟨hCl,hSub,hKind⟩ := mem_filter.mp hD
    exact c.witnesses_in_table p k hPrev h hCl hSub hn (hKind.resolve_left (ne_of_gt hn))
  have hFront : a.G.frontier a.d C k.val.exits a'.table F := by
    rw [hX]
    exact c.comparison.firstGood_frontier hN hGood _ (fun D hD hn => by
      obtain ⟨t,ht,hCl,hE,_⟩ := hAvail D hD hn
      exact ⟨t,ht,hCl,hE⟩)
  have hDegree (D : Shore a.G) (hD : D ∈ F) (hn : 1 < D.card) : (a.G.cut c.O D).card = 2 := by
    obtain ⟨_,hSub,hKind⟩ := mem_filter.mp (mem_filter.mp hD).1
    exact ((hKind.resolve_left (ne_of_gt hn)).resolve_left (fun he => hSub.not_ge (he ▸ subset_univ _))).1
  have hJ : a.G.joinsFrontier C k.val.exits F B :=
    FrontierInputQuotient.joins a' F c.O P hTwo c.integral.1 hX hDegree
  obtain ⟨ha,hCost⟩ := LocalAssembly.frontier_comparison a' hFront hJ
  have hQ : a.G.interCluster C F ⊆ c.charge.activeLabels := by
    intro e he
    have hOwn := c.comparison.inter_owner k.property hN he
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨a.G.owner_mem a.d c.root_mem e,?_⟩⟩
    exact hOwn.elim (fun h => h.symm ▸ hFlag) (fun h => Or.inl h)
  have hStop (D : Shore a.G) (hD : D ∈ F) :
      a.G.stopPrice a.d C k.val.exits a'.table D ≤
        c.charge.limit D + (a.G.cost a.d (a.G.internal (a.G.cut c.O D) C) : ℝ) := by
    by_cases hS : D.card = 1
    · rw [stopPrice,ite_eq_left hS]
      exact add_nonneg (c.charge.limit_nonneg D) (Rat.cast_nonneg.mpr (sum_nonneg fun e _ => a.hd e))
    · have hNon := (P.nonempty D hD).card_pos
      have hA := (mem_filter.mp hD).1
      have hBig : 1 < D.card := by omega
      obtain ⟨t,ht,hCl,hE,hCost⟩ := hAvail D hA hBig
      obtain ⟨hCl',hSub,hKind⟩ := mem_filter.mp hA
      have hStop := comparison_can_stop (d := a.d) c.integral.1 hGood hSub hCl' (hKind.resolve_left hS) hCl hE
      have hStop' : a.G.canStop C k.val.exits D t := hX.symm ▸ hStop
      have hPrice := stop_price_upper a' ht hStop'
      rw [hE,Rat.cast_add] at hPrice
      exact hPrice.trans (add_le_add hCost le_rfl)
  have hSum := sum_le_sum (s := F) hStop
  rw [sum_add_distrib,← Rat.cast_sum,FrontierInputQuotient.exit_cost a' F c.O P hTwo,Rat.cast_mul] at hSum
  have hInter := c.charge.inter_charge hQ
  have hLim := c.charge.limit_partition P
  have hNon : 0 ≤ (a.G.cost a.d B : ℝ) := Rat.cast_nonneg.mpr (sum_nonneg fun e _ => a.hd e)
  exact ⟨ha,by push_cast at hSum; linarith only [hCost,hSum,hInter,hLim,hNon]⟩

lemma local_bound (hPrev : c.previous p k.val.cluster)
    (h : (p.job k).valid) (hGood : c.good k.val.cluster) (hX : k.val.exits = a.G.cut c.O k.val.cluster) :
    let a' := p.frontier k h
    (LocalAssembly.offer a' c.L).valid = true ∧
      (a.G.cost a.d (LocalAssembly.offer a' c.L).bought : ℝ) ≤ c.charge.limit k.val.cluster := by
  let a' := p.frontier k h
  let F := a.G.children a.d k.val.cluster
  by_cases hSmall : F.card ≤ c.L ∧ ∀ D ∈ F,c.good D
  · obtain ⟨hOK,hCost⟩ := c.small_bound p k hPrev h hGood hX hSmall.1 hSmall.2
    obtain ⟨hOK',hBest⟩ := Offer.dominates_right a.d (LocalAssembly.frontierOffer a') (LocalAssembly.bounded a' c.L) hOK
    exact ⟨hOK',(Rat.cast_le.mpr hBest).trans hCost⟩
  · have hFlag : c.charge.flagged k.val.cluster := by
      by_cases hAr : F.card ≤ c.L
      · have hNo : ¬ ∀ D ∈ F,c.good D := fun hh => hSmall ⟨hAr,hh⟩
        push_neg at hNo
        exact Or.inr (Or.inl hNo)
      · exact Or.inr (Or.inr (lt_of_not_ge hAr))
    obtain ⟨hOK,hCost⟩ := c.frontier_bound p k hPrev h hGood hX hFlag
    obtain ⟨hOK',hBest⟩ := Offer.dominates_left a.d (LocalAssembly.frontierOffer a') (LocalAssembly.bounded a' c.L) hOK
    exact ⟨hOK',(Rat.cast_le.mpr hBest).trans hCost⟩

end ComparisonData
end WeightedECSS.Assembly
