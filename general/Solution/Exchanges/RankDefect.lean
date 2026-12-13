module

public import Solution.Optimization.SpanningTree
import Solution.Optimization.PriceIntegral
import Mathlib.Tactic

/-! The cheap arcs of a packed pair lie in two forests. Their rank defect
integrates to the difference between arc price and twice the tree price. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
namespace Graph

variable (G : Graph)

theorem proj_cheapArcs (D : Arcs G) (t : ℝ) :
    G.proj (G.cheapArcs D t) = (G.proj D).filter (fun e => (G.c e : ℝ) ≤ t) := by
  ext e
  simp only [proj, cheapArcs, mem_filter, mem_image]
  constructor
  · rintro ⟨a,⟨ha,hp⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,hp⟩
  · rintro ⟨⟨a,ha,rfl⟩,hp⟩
    exact ⟨a,⟨ha,hp⟩,rfl⟩

theorem proj_mono {A D : Arcs G} (h : A ⊆ D) : G.proj A ⊆ G.proj D :=
  image_subset_image h

private theorem joined_outTree {r : V G} {A : Arcs G} (hA : G.outTree r A) :
    ∀ u v, G.joined (G.proj A) u v := by
  intro u v
  apply (joined_iff G _ _ _).mpr
  intro S hs
  have hc := (cut_eq_empty_iff G _ _).mp hs
  have witnesses (W : Shore G) (hn : W.Nonempty) (hr : r ∉ W)
      (hcut : G.cut (G.proj A) W = ∅) : False := by
    obtain ⟨⟨e,b⟩,ha,hout,hin⟩ := hA.2 W hn hr
    have hh := (cut_eq_empty_iff G _ _).mp hcut e (mem_image_of_mem Prod.fst ha)
    cases b
    · exact hout (hh.mpr hin)
    · exact hout (hh.mp hin)
  have hc' : G.cut (G.proj A) (univ \ S) = ∅ := by
    apply (cut_eq_empty_iff G _ _).mpr
    intro e he
    simpa only [mem_sdiff,mem_univ,true_and] using not_congr (hc e he)
  have both {a b : V G} (ha : a ∈ S) (hb : b ∉ S) : False := by
    by_cases hr : r ∈ S
    · exact witnesses (univ \ S) ⟨b,mem_sdiff.mpr ⟨mem_univ _,hb⟩⟩
        (fun h => (mem_sdiff.mp h).2 hr) hc'
    · exact witnesses S ⟨a,ha⟩ hr hs
  exact ⟨fun hu => by_contra (both hu), fun hv => by_contra (both hv)⟩

theorem outTree_projection {r : V G} {A : Arcs G} (hA : G.outTree r A) :
    G.tree (G.proj A) ∧ Set.InjOn Prod.fst (↑A : Set (Arc G)) := by
  have hn := r.isLt
  have hjoin := G.joined_outTree hA
  obtain ⟨T,_,hTA,hT⟩ := G.exists_tree_extension (A := ∅) (by simp [forest]) (empty_subset _) hjoin
  have ht := G.tree_card hT (by omega)
  have hcard : (G.proj A).card = A.card := by
    have hlo := card_le_card hTA
    have hhi : (G.proj A).card ≤ A.card := card_image_le
    have ha := hA.1
    omega
  have he : T = G.proj A := eq_of_subset_of_card_le hTA (by rw [hcard,hA.1,ht])
  exact ⟨he ▸ hT, (card_image_iff.mp hcard)⟩

theorem packing_proj_joined {r : V G} {D : Arcs G} (hD : G.packing r D) :
    ∀ u v, G.joined (G.proj D) u v := by
  obtain ⟨A,B,hA,_,_,rfl⟩ := hD
  exact fun u v => joined_mono G (G.proj_mono (subset_union_left : A ⊆ A ∪ B))
    (G.joined_outTree hA u v)

theorem packing_card {r : V G} {D : Arcs G} (hD : G.packing r D) :
    D.card = 2 * (G.n - 1) := by
  obtain ⟨A,B,hA,hB,hdis,rfl⟩ := hD
  rw [card_union_of_disjoint hdis,hA.1,hB.1,two_mul]

theorem proj_card_le_rank {U A : Arcs G} (h : A ⊆ U) (hF : G.forest (G.proj A)) :
    (G.proj A).card ≤ G.graphicRank U := by
  obtain ⟨T,hAT,hTU,hT,hspan⟩ := G.exists_spanning_forest_extension hF (G.proj_mono h)
  have he := G.components_eq_of_spans hTU (fun e he => hspan _ _ (joined_of_mem G he))
  have hcard := G.forest_card T hT
  rw [he] at hcard
  have hle := card_le_card hAT
  unfold graphicRank
  omega

theorem packing_cheap_card_le_rank {r : V G} {D : Arcs G} (hD : G.packing r D) (t : ℝ) :
    (G.cheapArcs D t).card ≤ 2 * G.graphicRank (G.cheapArcs D t) := by
  obtain ⟨A,B,hA,hB,hdis,rfl⟩ := hD
  let U := G.cheapArcs (A ∪ B) t
  let P := G.cheapArcs A t
  let Q := G.cheapArcs B t
  obtain ⟨hAt,hAinj⟩ := G.outTree_projection hA
  obtain ⟨hBt,hBinj⟩ := G.outTree_projection hB
  have he : U = P ∪ Q := filter_union _ _ _
  have hd : Disjoint P Q :=
    hdis.mono (filter_subset _ _) (filter_subset _ _)
  have hpc : (G.proj P).card = P.card :=
    card_image_of_injOn (hAinj.mono (coe_subset.mpr (filter_subset _ _)))
  have hqc : (G.proj Q).card = Q.card :=
    card_image_of_injOn (hBinj.mono (coe_subset.mpr (filter_subset _ _)))
  have hfP : G.forest (G.proj P) := G.forest_mono hAt.1 (G.proj_mono (filter_subset _ _))
  have hfQ : G.forest (G.proj Q) := G.forest_mono hBt.1 (G.proj_mono (filter_subset _ _))
  have hp := G.proj_card_le_rank (show P ⊆ U from he.symm ▸ subset_union_left) hfP
  have hq := G.proj_card_le_rank (show Q ⊆ U from he.symm ▸ subset_union_right) hfQ
  rw [hpc] at hp
  rw [hqc] at hq
  change U.card ≤ 2 * G.graphicRank U
  have hc : U.card = P.card + Q.card := he ▸ card_union_of_disjoint hd
  omega

theorem arcPrice_integral (D : Arcs G) :
    G.arcPrice D = G.priceIntegral (fun t => ((D.card - (G.cheapArcs D t).card : ℕ) : ℝ)) := by
  have h := PriceIntegral.sum_price_mul D (fun a => (G.c a.1 : ℝ)) (fun _ => 1)
    G.priceSteps G.priceSteps_nonneg (fun a _ => mem_image_of_mem _ (mem_univ a.1))
  unfold priceIntegral arcPrice
  simp only [mul_one,sum_const,nsmul_eq_mul,prevPrice_eq_previous] at h ⊢
  rw [h]
  apply sum_congr rfl
  intro w _
  let t := PriceIntegral.previous G.priceSteps 0 w
  have hc : (D.filter (fun a => t < (G.c a.1 : ℝ))).card + (G.cheapArcs D t).card = D.card := by
    simpa only [not_lt,cheapArcs] using card_filter_add_card_filter_not (s := D) (fun a => t < (G.c a.1 : ℝ))
  have he : (D.filter (fun a => t < (G.c a.1 : ℝ))).card = D.card - (G.cheapArcs D t).card := by omega
  change (w - t) * ((D.filter (fun a => t < (G.c a.1 : ℝ))).card : ℝ) = _
  rw [he]

theorem packingMST_integral (D : Arcs G) (hn : 0 < G.n)
    (hconn : ∀ u v, G.joined (G.proj D) u v) :
    G.packingMST D = G.priceIntegral (fun t =>
      (((G.components (G.proj (G.cheapArcs D t))).card - 1 : ℕ) : ℝ)) := by
  let d : Point G := fun e => G.c e
  obtain ⟨T,hTD,hT,hopt,htail⟩ := G.exists_minimum_price_tree (G.proj D) d
    (fun e => by change 0 ≤ (G.c e : ℝ); exact_mod_cast G.nonneg e) hn hconn
  have he : G.packingMST D = G.mass d T := by
    apply IsLeast.csInf_eq
    refine ⟨⟨T,hTD,hT,?_⟩,?_⟩
    · simp [mass,price,d,Rat.cast_sum]
    · rintro _ ⟨S,hSD,hS,rfl⟩
      simpa only [mass,price,Rat.cast_sum,d] using hopt S hSD hS
  rw [he, G.mass_priceIntegral d T G.priceSteps G.priceSteps_nonneg
    (fun e _ => mem_image_of_mem _ (mem_univ e))]
  unfold priceIntegral
  simp only [prevPrice_eq_previous]
  apply sum_congr rfl
  intro w _
  rw [htail,proj_cheapArcs]

end Graph

open Graph

/-- The nonnegative deficiency counts missing cheap arcs in the two forests.
Its price integral subtracts the two tree costs from the directed cost. -/
theorem rank_defect (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ G.defect D t) ∧
    G.priceIntegral (G.defect D) = G.arcPrice D - 2*G.packingMST D := by
  constructor
  · intro t _
    unfold defect
    have h := G.packing_cheap_card_le_rank hD t
    have hr : ((G.cheapArcs D t).card : ℝ) ≤ 2 * (G.graphicRank (G.cheapArcs D t) : ℝ) := by
      exact_mod_cast h
    linarith
  · have hn : 0 < G.n := by have := r.isLt; omega
    rw [G.arcPrice_integral D,G.packingMST_integral D hn (G.packing_proj_joined hD)]
    unfold priceIntegral
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    let t := G.prevPrice 0 w
    let A := G.cheapArcs D t
    let B := G.components (G.proj A)
    have hB : 0 < B.card := Finset.card_pos.mpr
      ⟨G.component (G.proj A) r, (mem_components_iff G _ _).mpr ⟨r,rfl⟩⟩
    have hBn : B.card ≤ G.n := by
      simpa only [B,components,card_univ,Fintype.card_fin] using
        (card_image_le (s := (univ : Shore G)) (f := G.component (G.proj A)))
    have hd := G.packing_card hD
    have ha : A.card ≤ D.card := card_le_card (filter_subset _ _)
    change (w-t) * (2 * ((G.n - B.card : ℕ) : ℝ) - A.card) =
      (w-t) * ((D.card - A.card : ℕ) : ℝ) - 2 * ((w-t) * ((B.card - 1 : ℕ) : ℝ))
    rw [Nat.cast_sub hBn, Nat.cast_sub ha, Nat.cast_sub (by omega : 1 ≤ B.card), hd,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ G.n)]
    push_cast
    ring

end WeightedECSS
