module

public import Solution.Banks.BankScope
public import Solution.Banks.WeightedBlocks
public import Solution.Banks.PathConnectors
import all Solution.Banks.BankScope
import all Solution.Banks.WeightedBlocks
import all Solution.Banks.PathConnectors
import all Solution.Banks.DeficitCounts
import all Solution.Banks.BankWeights
import all Solution.Banks.OptionSemantics
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.QuotientConnectivity
import Solution.Graph.Connectivity
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Bound the number of residual chains using the omitted bank mass. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def Problem.totalSlack (p : Problem) : ℝ := ∑ D ∈ p.children, p.G.childSlack p.x D

private def Problem.totalDeficit (p : Problem) (Y : Edges p.G) : ℝ :=
  ∑ D ∈ p.children, p.G.bankDeficit Y p.x D

private def Problem.error (p : Problem) : ℝ :=
  1 + (p.totalDeficit p.data.complementary + p.totalSlack) + p.R.card

private theorem Problem.total_slack_nonneg (p : Problem) : 0 ≤ p.totalSlack := by
  rw [Problem.totalSlack,← p.sum_slack]
  exact sum_nonneg fun v _ => p.slack_nonneg v

private theorem Problem.total_deficit_nonneg (p : Problem) (Y : Edges p.G) : 0 ≤ p.totalDeficit Y :=
  sum_nonneg (fun D _ => p.G.bankDeficit_nonneg Y p.x p.nonneg D)

private theorem Problem.loss_mass (p : Problem) (S : Shore p.Q) :
    p.G.mass p.x (p.data.complementary \ p.Q.induceEdges p.data.complementary S) ≤
      2 * (Sᶜ : Shore p.Q).card + 2 * p.totalSlack := by
  let Y := p.data.complementary
  let T := (Sᶜ : Shore p.Q) ∩ p.roots
  have hCover : Y \ p.Q.induceEdges Y S ⊆ T.biUnion (fun v => p.Q.cut Y {v}) := by
    intro e he
    obtain ⟨he,hNo⟩ := mem_sdiff.mp he
    have hEnds := p.candidate_ends (p.complementary_candidates he)
    have hNe := p.label_ends_ne (p.complementary_candidates he)
    have hlift (v : V p.Q) (hv : v ∈ p.roots) (hV : v ∉ S) (hCross : e ∈ p.Q.cut Y {v}) :
        e ∈ T.biUnion (fun v => p.Q.cut Y {v}) :=
      mem_biUnion.mpr ⟨v,mem_inter.mpr ⟨mem_compl.mpr hV,hv⟩,hCross⟩
    by_cases hL : (p.Q.ends e).1 ∈ S
    · have hR : (p.Q.ends e).2 ∉ S := fun hR => hNo (mem_filter.mpr ⟨he,hL,hR⟩)
      exact hlift _ hEnds.2 hR ((p.Q.mem_cut_iff _ _ _).mpr
        ⟨he,fun h => hNe (mem_singleton.mp (h.mpr (mem_singleton_self _)))⟩)
    · exact hlift _ hEnds.1 hL ((p.Q.mem_cut_iff _ _ _).mpr
        ⟨he,fun h => hNe (mem_singleton.mp (h.mp (mem_singleton_self _))).symm⟩)
  have hLocal (v : V p.Q) (hv : v ∈ T) : p.G.mass p.x (p.Q.cut Y {v}) ≤ 2+2*p.slack v := by
    have hvR := (mem_inter.mp hv).2
    have hEq : p.Q.cut Y {v} = p.G.cut Y (p.G.component p.F v) := by
      simpa only [p.root_fixed hvR] using p.G.componentGraph_cut_singleton p.F Y v
    rw [hEq,Problem.slack,ite_eq_left hvR]
    have hn := p.G.bankDeficit_nonneg Y p.x p.nonneg (p.G.component p.F v)
    unfold bankDeficit at hn
    linarith only [hn]
  have hCount : (T.card : ℝ) ≤ ((Sᶜ : Shore p.Q).card : ℝ) := by
    exact_mod_cast card_le_card (inter_subset_left : T ⊆ Sᶜ)
  have hSlack := sum_le_sum_of_subset_of_nonneg (f := p.slack) (subset_univ T) (fun v _ _ => p.slack_nonneg v)
  rw [p.sum_slack] at hSlack
  calc
    _ ≤ p.G.mass p.x (T.biUnion (fun v => p.Q.cut Y {v})) :=
      sum_le_sum_of_subset_of_nonneg hCover (fun e _ _ => p.nonneg e)
    _ ≤ ∑ v ∈ T, p.G.mass p.x (p.Q.cut Y {v}) := p.G.mass_biUnion_le p.x p.nonneg _ _
    _ ≤ ∑ v ∈ T, (2+2*p.slack v) := sum_le_sum hLocal
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      change (∑ v ∈ T, p.slack v) ≤ p.totalSlack at hSlack
      linarith only [hCount,hSlack]

private theorem Problem.total_deficit_loss (p : Problem) {Y Y' : Edges p.G}
    (hY' : Y' ⊆ Y) (hY : Y ⊆ p.X) :
    p.totalDeficit Y' = p.totalDeficit Y + 2 * p.G.mass p.x (Y \ Y') := by
  let Z := Y \ Y'
  have hZ : Z ⊆ p.X := sdiff_subset.trans hY
  have hCross : Z ⊆ p.G.crossingLabels p.F :=
    fun e he => (p.G.mem_crossingLabels _ _).mpr (p.data.between e (hZ he))
  have hIn : p.G.internal Z p.C = Z := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).1,fun he =>
      mem_filter.mpr ⟨he,(mem_filter.mp (p.valid.2.2.2.2.1 (hZ he))).2⟩⟩
  have hOut : p.G.cut Z p.C = ∅ := by
    apply (p.G.cut_eq_empty_iff _ _).mpr
    intro e he
    have hx := (mem_filter.mp (p.valid.2.2.2.2.1 (hZ he))).2
    exact iff_of_true hx.1 hx.2
  have hEnds : ∀ e ∈ Z, ∃ v ∈ p.G.components p.F, ∃ w ∈ p.G.components p.F,
      v ≠ w ∧ (p.G.ends e).1 ∈ v ∧ (p.G.ends e).2 ∈ w :=
    fun e he => p.G.crossingLabels_ends p.F e (hCross he)
  have hsum := p.G.sum_cut_blocks (p.G.components p.F) Z (p.G.components_disjoint p.F) hEnds p.children
    (filter_subset _ _) p.x
  have hCover : p.children.biUnion id = p.C := p.valid.2.1
  rw [hCover,hIn,hOut] at hsum
  simp only [mass,sum_empty,add_zero] at hsum
  have hLocal (D : Shore p.G) :
      p.G.bankDeficit Y' p.x D = p.G.bankDeficit Y p.x D + p.G.mass p.x (p.G.cut Z D) := by
    have hSplit : p.G.cut Y D \ p.G.cut Y' D = p.G.cut Z D := by
      ext e
      simp only [Z,Graph.mem_cut_iff,mem_sdiff]
      tauto
    have hCutMass : p.G.mass p.x (p.G.cut Y D \ p.G.cut Y' D) + p.G.mass p.x (p.G.cut Y' D) =
        p.G.mass p.x (p.G.cut Y D) := sum_sdiff (p.G.cut_mono hY' D)
    rw [hSplit] at hCutMass
    unfold bankDeficit
    linarith only [hCutMass]
  unfold Problem.totalDeficit
  simp only [hLocal,sum_add_distrib]
  change (∑ c ∈ p.children, p.G.mass p.x (p.G.cut Z c)) = 2 * p.G.mass p.x Z at hsum
  rw [hsum]

private theorem Problem.residual_chain_bound (p : Problem) (S : Shore p.Q)
    (hShort : NoLongCycles (p.Q.simpleMask (p.Q.induceEdges p.data.leaders S)))
    (J : Edges p.G) (hJX : J ⊆ p.X)
    (hG : p.Q.simpleMask J = p.Q.simpleMask (p.Q.prunedBanks (p.Q.induceEdges p.data.leaders S))) :
    ((p.G.bankChildren ((p.F \ p.R) ∪ J) p.C).card : ℝ) ≤
      250 * (p.error + (Sᶜ : Shore p.Q).card) := by
  let A := p.Q.induceEdges p.data.leaders S
  let Y := p.Q.induceEdges p.data.complementary S
  let B := p.Q.prunedBanks A
  let K := p.Q.retainedBankMask A
  let L := leafBlocks (p.Q.simpleMask A)
  have hA : A ⊆ p.data.leaders := filter_subset _ _
  have hLoop : ∀ e ∈ A, (p.Q.ends e).1 ≠ (p.Q.ends e).2 :=
    fun e he => p.label_ends_ne (p.data.leader_candidate (hA he))
  have hSub : K ⊆ A := filter_subset _ _
  have hAX : A ⊆ p.X := fun _ h => p.data.leader_candidate (hA h)
  have hDel := p.Q.removed_bank_bound A (p.data.quotient_leaders_injective.mono hA) hShort hLoop
  have hDel' : ((p.F ∪ A) \ (p.F ∪ K)).card ≤ (A \ K).card := by
    apply card_le_card
    intro e he
    obtain ⟨he,hNot⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨(mem_union.mp he).resolve_left (fun h => hNot (mem_union_left _ h)),
      fun h => hNot (mem_union_right _ h)⟩
  have hKS : p.F ∪ K ⊆ p.F ∪ A := union_subset_union Subset.rfl hSub
  have hAS : p.F ∪ A ⊆ p.F ∪ p.X := union_subset_union Subset.rfl hAX
  have hK := p.scoped_count_le_add_diff hKS hAS
  have hPrune := p.scoped_quotient_count_eq (p.Q.pruned_bank_joined A hShort hLoop)
  have hY := p.scoped_quotient_count_eq (A := Y) (B := A) (fun u v =>
    ((p.Q.simpleMask_joined Y u v).symm.trans (by
      rw [p.retained_complementary_graph S]
      exact p.Q.simpleMask_joined A u v)))
  have hJ : p.G.bankChildren (p.F ∪ J) p.C = p.G.bankChildren (p.F ∪ B) p.C := by
    apply p.scoped_quotient_count_eq
    intro u v
    rw [← p.Q.simpleMask_joined,← p.Q.simpleMask_joined,hG]
  have hSplit := p.scoped_remove_restored J hJX
  rw [hJ,hPrune] at hSplit
  rw [← hY] at hK
  have hAllNat : (p.G.bankChildren ((p.F \ p.R) ∪ J) p.C).card ≤
      (p.G.bankChildren (p.F ∪ Y) p.C).card + 15*L.card + p.R.card := by
    change (A \ K).card ≤ 15*L.card at hDel
    change (p.G.bankChildren ((p.F \ p.R) ∪ J) p.C).card ≤
      (p.G.bankChildren (p.F ∪ K) p.C).card + p.R.card at hSplit
    omega
  have hAll : ((p.G.bankChildren ((p.F \ p.R) ∪ J) p.C).card : ℝ) ≤
      ((p.G.bankChildren (p.F ∪ Y) p.C).card : ℝ) + 15*L.card + p.R.card := by exact_mod_cast hAllNat
  have hDefCounts := p.G.bank_components_bound p.F Y p.C p.x p.nonneg p.cut_mass
  change _ ≤ 1 + p.totalDeficit Y/2 at hDefCounts
  have hLeaves := p.residual_leaves_bound S
  dsimp only at hLeaves
  rw [p.sum_slack,p.sum_deficit] at hLeaves
  change (L.card : ℝ) ≤ 2*(p.totalSlack+p.totalDeficit Y) at hLeaves
  have hLoss := p.loss_mass S
  change p.G.mass p.x (p.data.complementary \ Y) ≤ 2 * (Sᶜ : Shore p.Q).card + 2 * p.totalSlack at hLoss
  have hDef := p.total_deficit_loss (Y' := Y) (filter_subset _ _) p.complementary_candidates
  unfold Problem.error
  linarith only [hAll,hDefCounts,hLeaves,hLoss,hDef,p.total_slack_nonneg,
    p.total_deficit_nonneg p.data.complementary,Nat.cast_nonneg (α := ℝ) p.R.card,
    Nat.cast_nonneg (α := ℝ) (Sᶜ : Shore p.Q).card]

end WeightedECSS.Bank
