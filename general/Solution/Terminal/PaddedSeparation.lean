module

public import Solution.Terminal.PaddedVertices
public import Solution.Terminal.GadgetSeparation
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Account for the extra vertices in both outcomes of the odd-cut test. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal)

private theorem sum_singleton_mass (Q : Graph) (S : Shore Q) (p : Point Q)
    (hEnds : ∀ e, (Q.ends e).1 ≠ (Q.ends e).2) :
    (∑ z ∈ S, Q.mass p (Q.cut univ {z})) = 2*Q.mass p (Q.internal univ S) + Q.mass p (Q.cut univ S) := by
  let singleton : V Q ↪ Shore Q := ⟨fun v => {v},singleton_injective⟩
  have hDis : ∀ v ∈ univ.map singleton, ∀ w ∈ univ.map singleton, v ≠ w → Disjoint v w := by
    intro v hv w hw h
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    obtain ⟨b,_,rfl⟩ := mem_map.mp hw
    apply disjoint_left.mpr
    intro x hx hy
    exact h (congrArg singleton (mem_singleton.mp hx |>.symm.trans (mem_singleton.mp hy)))
  have hPair (e : E Q) (_ : e ∈ univ) : ∃ v ∈ univ.map singleton, ∃ w ∈ univ.map singleton,
      v ≠ w ∧ (Q.ends e).1 ∈ v ∧ (Q.ends e).2 ∈ w :=
    ⟨_,mem_map.mpr ⟨_,mem_univ _,rfl⟩,_,mem_map.mpr ⟨_,mem_univ _,rfl⟩,
      fun h => hEnds e (singleton.injective h),mem_singleton_self _,mem_singleton_self _⟩
  have hU : S.map singleton ⊆ univ.map singleton := map_subset_map.mpr (subset_univ _)
  have he := Q.sum_cut_blocks (univ.map singleton) univ hDis hPair (S.map singleton) hU p
  have hUnion : (S.map singleton).biUnion id = S := by
    ext v
    simp [singleton]
  rw [hUnion,sum_map] at he
  exact he

theorem paddedError_nonneg (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (hx : ∀ e, 0 ≤ x e) (hr : ∀ v ∈ T.blocks, 0 ≤ r v) (z : V (paddedGadget T hT)) :
    0 ≤ paddedError T hT x r z := by
  apply sum_nonneg
  intro v _
  split
  · exact terminal_gadget_error_nonneg T x hx r hr v
  · exact le_rfl

theorem padded_error_test_sum (hT : G.terminalOK T) (x : Guide G) (r : Shore G → ℚ)
    (S : Shore (paddedGadget T hT)) :
    (∑ z ∈ S, paddedTestError T hT x r z) = (∑ z ∈ S, paddedError T hT x r z) + (S ∩ ghostSlots T hT).card := by
  simp only [paddedTestError,sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]

theorem padded_odd_error (hT : G.terminalOK T) (x y : Guide G) (r : Shore G → ℚ)
    (hy : ∀ e ∉ T.labels, y e = 0)
    (hDegree : ∀ v ∈ T.blocks, G.terminalDegree T y v ≤ (T.demand v : ℚ))
    (hTest : ∀ S : Shore (paddedGadget T hT), Odd S.card →
      (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y) ((paddedGadget T hT).cut univ S) +
        (∑ z ∈ S, paddedTestError T hT x r z) ≥ 1) :
    let Q := paddedGadget T hT
    let p := realPoint (paddedGadgetPoint T hT y)
    ∀ S : Shore Q, Odd S.card → 2 * Q.mass p (Q.internal univ S) ≤
      (S.card : ℝ)-1 + ∑ z ∈ S, (paddedError T hT x r z : ℝ) := by
  let Q := paddedGadget T hT
  let w := paddedGadgetPoint T hT y
  let p := realPoint w
  dsimp only
  intro S hOdd
  have hCut := (Rat.cast_le (K := ℝ)).mpr (hTest S hOdd)
  rw [padded_error_test_sum] at hCut
  simp only [Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_sum,Graph.matchMass_cast] at hCut
  have hDeg (z : V Q) : Q.mass p (Q.cut univ {z}) ≤ if z ∈ ghostSlots T hT then (0 : ℝ) else 1 := by
    by_cases hz : z ∈ ghostSlots T hT
    · rw [ite_eq_left hz]
      have h := padded_ghost_degree_zero T hT y hy z hz
      have hh := congrArg (fun q : ℚ => (q : ℝ)) h
      rw [Q.matchMass_cast,Rat.cast_zero] at hh
      exact hh.le
    · rw [ite_eq_right hz]
      have h := (Rat.cast_le (K := ℝ)).mpr (padded_vertex_degree T hT y hy hDegree z)
      simpa only [Graph.matchMass_cast,Rat.cast_one] using h
  have hDegSum := sum_le_sum (s := S) (fun z _ => hDeg z)
  have hCount : (∑ z ∈ S, if z ∈ ghostSlots T hT then (0 : ℝ) else 1) =
      S.card - (S ∩ ghostSlots T hT).card := by
    have he (z : V Q) : (if z ∈ ghostSlots T hT then (0:ℝ) else 1) =
        if z ∉ ghostSlots T hT then 1 else 0 := by
      by_cases h : z ∈ ghostSlots T hT <;> simp [h]
    simp_rw [he]
    rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,nsmul_eq_mul,mul_one]
    rw [card_sdiff,inter_comm,Nat.cast_sub (card_le_card inter_subset_left)]
  rw [hCount] at hDegSum
  have hEq := sum_singleton_mass Q S p (paddedGadgetEnds_loopless T hT)
  linarith only [hEq,hDegSum,hCut]

private theorem padded_noghost_and_nosplit (hT : G.terminalOK T) (x y : Guide G) (r : Shore G → ℚ)
    (hy : ∀ e ∉ T.labels, y e = 0) (hy0 : ∀ e, y e ∈ Set.Icc (0:ℚ) 1)
    (hx : ∀ e, 0 ≤ x e) (hr : ∀ v ∈ T.blocks, 0 ≤ r v)
    (S : Shore (paddedGadget T hT))
    (hCut : (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y) ((paddedGadget T hT).cut univ S) +
      (∑ z ∈ S, paddedTestError T hT x r z) < 1) :
    (S ∩ ghostSlots T hT).card = 0 ∧ (univ.filter fun e => paddedExtraCrosses T S e).card = 0 := by
  rw [padded_cut_mass T hT y hy,padded_error_test_sum] at hCut
  have h0 : 0 ≤ G.terminalGadgetCut T hT y (paddedActiveShore T hT S) := by
    apply sum_nonneg
    intro j _
    split
    · exact terminal_gadget_weight_nonneg T hT y hy0 j
    · exact le_rfl
  have h1 := sum_nonneg (s := S) fun a _ => paddedError_nonneg T hT x r hx hr a
  constructor <;> by_contra! h
  · have hh : (1:ℚ) ≤ ((S ∩ ghostSlots T hT).card : ℚ) := by exact_mod_cast (show 1 ≤ _ from Nat.pos_of_ne_zero h)
    linarith
  · have hh : (1:ℚ) ≤ ((univ.filter fun e => paddedExtraCrosses T S e).card : ℚ) := by
      exact_mod_cast (show 1 ≤ _ from Nat.pos_of_ne_zero h)
    linarith

private theorem padded_odd_of_noghost (hT : G.terminalOK T) (S : Shore (paddedGadget T hT))
    (hg : (S ∩ ghostSlots T hT).card = 0)
    (hp : (univ.filter fun e => paddedExtraCrosses T S e).card = 0)
    (hOdd : Odd S.card) : Odd (paddedActiveShore T hT S).card := by
  let A := (paddedActiveShore T hT S).map (paddedVertexEmbedding T hT)
  let B := (S.preimage (paddingVertex T hT) (paddingVertex T hT).injective.injOn).map (paddingVertex T hT)
  have hUnion : S = A ∪ B := by
    ext z
    constructor
    · intro hz
      have hn : z ∉ ghostSlots T hT := fun h => by
        have hEmpty := card_eq_zero.mp hg
        have hm : z ∈ S ∩ ghostSlots T hT := mem_inter.mpr ⟨hz,h⟩
        rw [hEmpty] at hm
        exact notMem_empty _ hm
      have hm : z ∈ univ.map (paddedVertexEmbedding T hT) ∨ z ∈ univ.map (paddingVertex T hT) := by
        simpa only [ghostSlots,mem_compl,not_not,mem_union] using hn
      rcases hm with he | he
      · obtain ⟨v,_,rfl⟩ := mem_map.mp he
        exact mem_union_left _ (mem_map.mpr ⟨v,mem_preimage.mpr hz,rfl⟩)
      · obtain ⟨v,_,rfl⟩ := mem_map.mp he
        exact mem_union_right _ (mem_map.mpr ⟨v,mem_preimage.mpr hz,rfl⟩)
    · intro hz
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
        exact mem_preimage.mp hv
      · obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
        exact mem_preimage.mp hv
  have hDis : Disjoint A B := (padded_vertex_disjoint T hT).mono
    (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
  have hCard : S.card = (paddedActiveShore T hT S).card + B.card := by
    conv_lhs => rw [hUnion,card_union_of_disjoint hDis]
    simp only [A,card_map]
  have hB : B.card = ∑ z : {e : E G // e ∉ T.labels} × Bool, (if (paddingVertex T hT z) ∈ S then 1 else 0 : ℕ) := by
    dsimp only [B]
    rw [card_map,← sum_filter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    congr 1
    ext z
    simp only [mem_preimage,mem_filter,mem_univ,true_and]
  have hSame (e : {e : E G // e ∉ T.labels}) :
      (paddingVertex T hT (e,false)) ∈ S ↔ (paddingVertex T hT (e,true)) ∈ S := by
    by_contra hn
    have hm : e ∈ univ.filter (paddedExtraCrosses T S) := mem_filter.mpr ⟨mem_univ _,hn⟩
    rw [card_eq_zero.mp hp] at hm
    exact notMem_empty _ hm
  rw [Fintype.sum_prod_type] at hB
  have he (e : {e : E G // e ∉ T.labels}) :
      (∑ b : Bool, (if (paddingVertex T hT (e,b)) ∈ S then 1 else 0 : ℕ)) =
        2*(if paddingVertex T hT (e,false) ∈ S then 1 else 0) := by
    rw [Fintype.sum_bool]
    simp only [← hSame e]
    split <;> decide
  simp_rw [he,← mul_sum] at hB
  rw [hB] at hCard
  obtain ⟨k,hk⟩ := hOdd
  refine ⟨k-(∑ e : {e : E G // e ∉ T.labels}, if paddingVertex T hT (e,false) ∈ S then 1 else 0),?_⟩
  omega

theorem padded_cut_violation (hT : G.terminalOK T) (x : Guide G) (hx : G.ordinary (realPoint x))
    (hDemand : ∀ v ∈ T.blocks, G.demandHolds T v (realPoint x))
    (S : Shore (paddedGadget T hT)) (hOdd : Odd S.card)
    (hCut : (paddedGadget T hT).matchMass (paddedGadgetPoint T hT (G.trimmedTerminal T x)) ((paddedGadget T hT).cut univ S) +
      (∑ z ∈ S, paddedTestError T hT x (fun v => terminalPenaltyValue (T.penalty v) x) z) < 1) :
    let U := gadgetRowBlocks T (paddedActiveShore T hT S)
    let J := gadgetRowLabels T (paddedActiveShore T hT S)
    G.rowIndex T U J ∧ ¬ G.terminalRow T U J (realPoint x) := by
  let y := G.trimmedTerminal T x
  let r (v : Shore G) := terminalPenaltyValue (T.penalty v) x
  have hOutside (e : E G) (he : e ∉ T.labels) : y e = 0 := by simp [y,trimmedTerminal,he]
  have hx0 (e : E G) : 0 ≤ x e := (Rat.cast_nonneg (K := ℝ)).mp (hx.1.1 e).1
  have hy0 (e : E G) : y e ∈ Set.Icc (0:ℚ) 1 := by
    have hUpper : (x e : ℝ) ≤ (1 : ℝ) := (hx.1.1 e).2
    exact ⟨(G.trimmedTerminal_bounds T x hx0 e).1,
      (G.trimmedTerminal_bounds T x hx0 e).2.trans (by exact_mod_cast hUpper)⟩
  have hr (v : Shore G) (hv : v ∈ T.blocks) : 0 ≤ r v := terminalPenaltyValue_nonneg T hT x hx ⟨v,hv⟩
  obtain ⟨hg,hp⟩ := padded_noghost_and_nosplit T hT x y r hOutside hy0 hx0 hr S hCut
  have hOdd' := padded_odd_of_noghost T hT S hg hp hOdd
  rw [padded_cut_mass T hT y hOutside,padded_error_test_sum,padded_error_preimage,hg,hp,
    Nat.cast_zero,add_zero,add_zero] at hCut
  exact terminal_gadget_violation T hT x hx hDemand (paddedActiveShore T hT S) hOdd' hCut

end WeightedECSS.Graph
