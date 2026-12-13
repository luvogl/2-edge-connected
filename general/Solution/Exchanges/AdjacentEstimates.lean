module

public import Solution.Exchanges.SimultaneousRank
public import Solution.Optimization.Mean
import Solution.Optimization.PriceIntegral
import Mathlib.Tactic

/-! Compare the gain and loss on an intended move with the weighted gains
and losses on its adjacent exchanges. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem priceIntegral_mono {f g : ℝ → ℝ} (h : ∀ t, f t ≤ g t) :
    G.priceIntegral f ≤ G.priceIntegral g := by
  apply sum_le_sum
  intro w hw
  exact mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr
    (PriceIntegral.previous_le _ (G.priceSteps_nonneg w hw)))

theorem priceIntegral_sub (f g : ℝ → ℝ) :
    G.priceIntegral (fun t => f t - g t) = G.priceIntegral f - G.priceIntegral g := by
  simp only [priceIntegral,mul_sub,sum_sub_distrib]

theorem mean_priceIntegral {α : Type} (l : Mix α) (f : α → ℝ → ℝ) :
    mean l (fun a => G.priceIntegral (f a)) = G.priceIntegral (fun t => mean l (fun a => f a t)) := by
  unfold priceIntegral
  rw [mean_finset_sum]
  exact sum_congr rfl fun w _ => mean_scale l (fun a => f a (G.prevPrice 0 w)) _

@[expose] def rankGain (D Y : Arcs G) (t : ℝ) : ℕ :=
  G.graphicRank (G.cheapArcs D t ∪ G.cheapArcs Y t) - G.graphicRank (G.cheapArcs D t)

theorem rankGain_eq_components (D Y : Arcs G) (t : ℝ) :
    G.rankGain D Y t = (G.priceParts D t).card - (G.priceParts (D ∪ Y) t).card := by
  simp only [rankGain,graphicRank,priceParts,G.cheapArcs_union]
  have h := G.components_card_le_vertices (G.proj (G.cheapArcs D t))
  have h' := G.components_card_le_vertices (G.proj (G.cheapArcs D t ∪ G.cheapArcs Y t))
  omega

theorem mstGain_integral {r : V G} {D : Arcs G} (hD : G.packing r D) (Y : Arcs G) :
    G.mstGain D Y = G.priceIntegral (fun t => (G.rankGain D Y t : ℝ)) := by
  have hn := r.isLt
  have hconn := G.packing_proj_joined hD
  have hconn' (u v : V G) : G.joined (G.proj (D ∪ Y)) u v :=
    joined_mono G (G.proj_mono subset_union_left) (hconn u v)
  rw [mstGain,G.packingMST_integral D (by omega) hconn,
    G.packingMST_integral (D ∪ Y) (by omega) hconn',← G.priceIntegral_sub]
  unfold priceIntegral
  apply sum_congr rfl
  intro w _
  let t := G.prevPrice 0 w
  change (w-t) * ((((G.priceParts D t).card - 1 : ℕ) : ℝ) -
    (((G.priceParts (D ∪ Y) t).card - 1 : ℕ) : ℝ)) = (w-t) * (G.rankGain D Y t : ℝ)
  congr 1
  rw [G.rankGain_eq_components]
  have hmn : (G.priceParts (D ∪ Y) t).card ≤ (G.priceParts D t).card := by
    simp only [priceParts,G.cheapArcs_union]
    exact G.components_card_antitone (G.proj_mono subset_union_left)
  have hp (A : Arcs G) : 1 ≤ (G.priceParts A t).card :=
    card_pos.mpr ⟨_,(mem_components_iff G _ _).mpr ⟨r,rfl⟩⟩
  change (((G.priceParts D t).card - 1 : ℕ) : ℝ) -
    (((G.priceParts (D ∪ Y) t).card - 1 : ℕ) : ℝ) = _
  rw [Nat.cast_sub (hp D),Nat.cast_sub (hp (D ∪ Y)),Nat.cast_sub hmn]
  ring

theorem mstLoss_integral {r : V G} {Y : Arcs G} (hY : G.packing r Y) (D : Arcs G) :
    G.mstLoss D Y = G.priceIntegral (fun t => (G.rankGain Y D t : ℝ)) := by
  rw [← G.mstGain_integral hY D, mstGain,mstLoss,union_comm]

private theorem mean_removed (D Y : Arcs G) {r : V G} {l : Mix (Arcs G)}
    (hl : G.moveList r D Y l) {a : Arc G} (ha : a ∈ D) :
    mean l (fun N => if a ∉ N then 1 else 0) ≤ 1 := by
  have h := hl.2.1 a
  have he : (fun N => G.arcIndicator N a - G.arcIndicator D a) =
      fun N => -(if a ∉ N then (1:ℝ) else 0) := by
    funext N
    by_cases hn : a ∈ N <;> simp [arcIndicator,ha,hn]
  rw [he] at h
  have hn := mean_scale l (fun N => if a ∉ N then (1:ℝ) else 0) (-1)
  simp only [neg_one_mul] at hn
  rw [hn] at h
  by_cases hy : a ∈ Y <;> simp only [arcIndicator,ha,hy,ite_true,ite_false] at h <;> linarith

private theorem mean_added (D Y : Arcs G) {r : V G} {l : Mix (Arcs G)}
    (hl : G.moveList r D Y l) {a : Arc G} (ha : a ∉ D) (hy : a ∈ Y) :
    mean l (fun N => G.arcIndicator N a) = 1 := by
  simpa [arcIndicator,ha,hy] using (hl.2.1 a).symm

theorem adjacent_rank_loss {r : V G} {D Y : Arcs G} {l : Mix (Arcs G)}
    (hD : G.packing r D) (hl : G.moveList r D Y l) (t : ℝ) :
    mean l (fun N => (G.rankGain N D t : ℝ)) ≤ G.defect D t := by
  obtain ⟨K,hK,hkd,hr⟩ := simultaneous_rank G r D hD t
  have hle : mean l (fun N => (G.rankGain N D t : ℝ)) ≤
      mean l (fun N => ((K \ N).card : ℝ)) := by
    apply mean_mono_support l (fun a ha => (hl.1 a ha).2)
    intro a ha
    have := hr a.1 (hl.1 a ha).1
    rw [union_comm] at this
    exact_mod_cast this
  refine hle.trans (le_trans ?_ hkd)
  have he (N : Arcs G) : ((K \ N).card : ℝ) = ∑ a ∈ K, if a ∉ N then 1 else 0 := by
    rw [← sum_filter]
    simp [filter_notMem_eq_sdiff]
  simp_rw [he,mean_finset_sum]
  calc
    _ ≤ ∑ _ ∈ K, (1:ℝ) :=
      sum_le_sum fun a ha => mean_removed G D Y hl ((G.cheapArcs_subset D t) (hK ha))
    _ = _ := by simp

theorem adjacent_rank_gain {r : V G} {D Y : Arcs G} {l : Mix (Arcs G)}
    (hl : G.moveList r D Y l) (t : ℝ) :
    (G.rankGain D Y t : ℝ) ≤ mean l (fun N => (G.rankGain D N t : ℝ)) := by
  let A := G.cheapArcs D t
  let B := G.cheapArcs Y t
  obtain ⟨F,hF,hr,hind⟩ := G.exists_rank_extension A B
  have hFcard : G.rankGain D Y t = F.card := by
    change G.graphicRank (A ∪ B) - G.graphicRank A = F.card
    rw [← hr,hind F Subset.rfl]
    omega
  have hcost (a : Arc G) (ha : a ∈ F) : (G.c a.1 : ℝ) ≤ t :=
    (mem_filter.mp (mem_sdiff.mp (hF ha)).1).2
  have hgain (N : Arcs G) : (F ∩ N).card ≤ G.rankGain D N t := by
    let S := F ∩ N
    have hs : S ⊆ G.cheapArcs N t := by
      intro a ha
      exact mem_filter.mpr ⟨(mem_inter.mp ha).2,hcost a (mem_inter.mp ha).1⟩
    have he := hind S inter_subset_left
    have hle := G.graphicRank_mono (union_subset_union (Subset.rfl : A ⊆ A) hs)
    change S.card ≤ G.graphicRank (A ∪ G.cheapArcs N t) - G.graphicRank A
    omega
  have hsum : mean l (fun N => ((F ∩ N).card : ℝ)) = F.card := by
    simp_rw [inter_comm F,← G.sum_arcIndicator,mean_finset_sum]
    calc
      _ = ∑ _ ∈ F, (1:ℝ) := by
        apply sum_congr rfl
        intro a ha
        obtain ⟨hYa,hDa⟩ := mem_sdiff.mp (hF ha)
        exact mean_added G D Y hl (fun hd => hDa (mem_filter.mpr ⟨hd,hcost a ha⟩))
          (G.cheapArcs_subset Y t hYa)
      _ = _ := by simp
  rw [hFcard,← hsum]
  exact mean_mono_support l (fun a ha => (hl.1 a ha).2) (fun a _ => by exact_mod_cast hgain a.1)

end Graph

open Graph

/-- The expected loss is bounded by the defect budget. The intended gain
is bounded by the weighted gains of its adjacent exchanges. -/
theorem adjacent_estimates (G : Graph) (r : V G) (D Y : Arcs G) (l : Mix (Arcs G))
    (hD : G.packing r D) (_hY : G.packing r Y) (hl : G.moveList r D Y l) :
    mean l (G.mstLoss D) ≤ G.arcPrice D - 2*G.packingMST D ∧
    G.mstGain D Y ≤ mean l (G.mstGain D) := by
  constructor
  · rw [← (rank_defect G r D hD).2]
    calc
      _ = mean l (fun N => G.priceIntegral (fun t => (G.rankGain N D t : ℝ))) :=
        mean_congr_support l fun a ha => G.mstLoss_integral (hl.1 a ha).1.2.1 D
      _ = G.priceIntegral (fun t => mean l (fun N => (G.rankGain N D t : ℝ))) :=
        G.mean_priceIntegral _ _
      _ ≤ _ := G.priceIntegral_mono (G.adjacent_rank_loss hD hl)
  · have hg : G.mstGain D = fun N => G.priceIntegral (fun t => (G.rankGain D N t : ℝ)) :=
      funext (G.mstGain_integral hD)
    rw [G.mstGain_integral hD Y,hg,G.mean_priceIntegral]
    exact G.priceIntegral_mono (G.adjacent_rank_gain hl)

end WeightedECSS
