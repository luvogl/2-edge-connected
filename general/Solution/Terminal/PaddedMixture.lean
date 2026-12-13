module

public import Solution.Terminal.PaddedSeparation
public import Solution.Matching.OddSetLoss
import Solution.Optimization.Mean
import Mathlib.Tactic

/-! Transfer matching marginals and the cardinality guarantee to physical labels. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal)

@[expose] def paddedProject (hT : G.terminalOK T) (H : Edges (paddedGadget T hT)) : Edges G :=
  gadgetProject T hT (paddedActiveMatching T hT H)

@[expose] def paddedProjectMix (hT : G.terminalOK T) (w : Mix (Edges (paddedGadget T hT))) : Mix (Edges G) :=
  w.map (fun a => (paddedProject T hT a.1,a.2))

private theorem mean_paddedProjectMix (hT : G.terminalOK T) (w : Mix (Edges (paddedGadget T hT))) (f : Edges G → ℝ) :
    mean (paddedProjectMix T hT w) f = mean w (fun H => f (paddedProject T hT H)) := by
  simp only [mean,paddedProjectMix,List.map_map,Function.comp_def]

theorem padded_project_distribution (hT : G.terminalOK T) (w : Mix (Edges (paddedGadget T hT)))
    (hw : distribution w) : distribution (paddedProjectMix T hT w) := by
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hw.1 _ hb
  · simpa only [paddedProjectMix,List.map_map,Function.comp_def] using hw.2

theorem padded_project_support (hT : G.terminalOK T) (w : Mix (Edges (paddedGadget T hT)))
    (hH : ∀ a ∈ w, ∀ v, (paddedGadget T hT).degree a.1 v ≤ 1) :
    ∀ a ∈ paddedProjectMix T hT w, a.1 ⊆ T.labels ∧
      ∀ v ∈ T.blocks, (G.cut a.1 v).card ≤ T.demand v := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have hm := padded_active_matching T hT b.1 (hH b hb)
  exact ⟨gadget_project_subset T hT _,fun v hv => gadget_project_degree T hT _ hm ⟨v,hv⟩⟩

theorem padded_project_marginal (hT : G.terminalOK T) (y : Guide G) (hy0 : ∀ e, 0 ≤ y e)
    (w : Mix (Edges (paddedGadget T hT))) (hw : distribution w)
    (hM : ∀ e, mean w (fun H => (paddedGadget T hT).incidence H e) ≤ realPoint (paddedGadgetPoint T hT y) e)
    (e : E G) : mean (paddedProjectMix T hT w) (fun H => G.incidence H e) ≤ realPoint y e := by
  rw [mean_paddedProjectMix]
  by_cases he : e ∈ T.labels
  · let Q := paddedGadget T hT
    let a : TerminalLabel T := ⟨e,he⟩
    let v := G.terminalPort T hT a false
    let l (i : Fin (T.demand v)) := paddedActiveLabel T hT (Sum.inr ⟨(a,false),i⟩)
    have hPoint (H : Edges Q) : G.incidence (paddedProject T hT H) e ≤ ∑ i : Fin (T.demand v), Q.incidence H (l i) := by
      by_cases h : e ∈ paddedProject T hT H
      · have hu := (gadget_project_mem T hT (paddedActiveMatching T hT H) a).mp h
        obtain ⟨i,hi⟩ := hu.1
        have hI : l i ∈ H := by
          change paddedActiveLabel T hT (Sum.inr ⟨(a,false),i⟩) ∈ H
          exact mem_preimage.mp hi
        have hh := single_le_sum (f := fun i : Fin (T.demand v) => Q.incidence H (l i))
          (fun j _ => by unfold incidence; split <;> norm_num) (mem_univ i)
        simpa only [incidence,ite_eq_left hI,ite_eq_left h] using hh
      · rw [incidence,ite_eq_right h]
        exact sum_nonneg fun i _ => by unfold incidence; split <;> norm_num
    calc
      _ ≤ mean w (fun H => ∑ i : Fin (T.demand v), Q.incidence H (l i)) :=
        mean_mono_support w hw.1 (fun a _ => hPoint a.1)
      _ = ∑ i : Fin (T.demand v), mean w (fun H => Q.incidence H (l i)) := mean_finset_sum w univ _
      _ ≤ ∑ i : Fin (T.demand v), (G.terminalGadgetWeight T hT y (Sum.inr ⟨(a,false),i⟩) : ℝ) := by
        apply sum_le_sum
        intro i _
        exact (hM (l i)).trans_eq (congrArg (fun q : ℚ => (q : ℝ)) (padded_active_weight T hT y (Sum.inr ⟨(a,false),i⟩)))
      _ = _ := by
        rw [← Rat.cast_sum]
        exact congrArg (fun q : ℚ => (q : ℝ)) (terminal_attachment_weight_sum T hT y (a,false))
  · have hh (H : Edges (paddedGadget T hT)) : G.incidence (paddedProject T hT H) e = 0 := by
      exact ite_eq_right (fun h => he (gadget_project_subset T hT _ h))
    simp only [hh,mean_const,mul_zero]
    exact (Rat.cast_nonneg (K := ℝ)).mpr (hy0 e)

private theorem padded_match_card (hT : G.terminalOK T) (H : Edges (paddedGadget T hT))
    (hDeg : ∀ v, (paddedGadget T hT).degree H v ≤ 1) :
    (H ∩ positiveGadgetLabels T hT).card ≤ G.m + (paddedProject T hT H).card := by
  let A := univ.map (paddedLabelEmbedding T hT)
  let B := univ.map (paddingLabel T hT)
  have he : H ∩ positiveGadgetLabels T hT = (H ∩ A) ∪ (H ∩ B) := by
    ext e
    simp only [positiveGadgetLabels,mem_inter,mem_union,A,B]
    tauto
  have hDis : Disjoint (H ∩ A) (H ∩ B) := (padded_label_disjoint T hT).mono inter_subset_right inter_subset_right
  have hA : H ∩ A = (paddedActiveMatching T hT H).map (paddedLabelEmbedding T hT) := by
    ext e
    constructor
    · intro he
      obtain ⟨j,_,rfl⟩ := mem_map.mp (mem_inter.mp he).2
      exact mem_map.mpr ⟨j,mem_preimage.mpr (mem_inter.mp he).1,rfl⟩
    · intro he
      obtain ⟨j,hj,rfl⟩ := mem_map.mp he
      exact mem_inter.mpr ⟨mem_preimage.mp hj,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩
  have hB : B.card = G.m-T.labels.card := by
    dsimp only [B]
    rw [card_map,card_univ]
    have h : Fintype.card {e : E G // e ∉ T.labels} = T.labelsᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_compl.symm))
    rw [h,card_compl,Fintype.card_fin]
  have hItem := gadget_project_card T hT (paddedActiveMatching T hT H) (padded_active_matching T hT H hDeg)
  have hc : (H ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have hLe : T.labels.card ≤ G.m := by simpa only [Fintype.card_fin] using card_le_univ T.labels
  rw [he,card_union_of_disjoint hDis,hA,card_map]
  rw [hB] at hc
  change _ ≤ G.m + (gadgetProject T hT (paddedActiveMatching T hT H)).card
  omega

theorem padded_project_mean (hT : G.terminalOK T) (y : Guide G)
    (w : Mix (Edges (paddedGadget T hT))) (hw : distribution w)
    (hH : ∀ a ∈ w, ∀ v, (paddedGadget T hT).degree a.1 v ≤ 1)
    (hM : ∀ e, mean w (fun H => (paddedGadget T hT).incidence H e) ≤ realPoint (paddedGadgetPoint T hT y) e) :
    mean w (fun H => (H.card : ℝ)) - G.m ≤ mean (paddedProjectMix T hT w) (fun H => H.card) := by
  let Q := paddedGadget T hT
  let A := positiveGadgetLabels T hT
  have h0 (e : E Q) (he : e ∉ A) : mean w (fun H => Q.incidence H e) = 0 := by
    refine le_antisymm ?_ ?_
    · have h := hM e
      change _ ≤ (paddedGadgetPoint T hT y e : ℝ) at h
      rw [padded_weight_outside T hT y e he,Rat.cast_zero] at h
      exact h
    · have h := mean_mono_support w (f := fun _ => 0) (g := fun H => Q.incidence H e) hw.1
        (fun a (_ : a ∈ w) => show (0 : ℝ) ≤ Q.incidence a.1 e by unfold incidence; split <;> norm_num)
      simpa only [mean_const,mul_zero] using h
  have hFilter : mean w (fun H => ((H ∩ A).card : ℝ)) = mean w (fun H => (H.card : ℝ)) := by
    have hc (H : Edges Q) : ((H ∩ A).card : ℝ) = ∑ e ∈ A, Q.incidence H e := by
      simp only [incidence,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,inter_comm]
    simp_rw [hc]
    rw [mean_finset_sum,Q.matching_mean_card]
    exact sum_subset (subset_univ _) (fun e _ he => h0 e he)
  have hPoint := mean_mono_support w (f := fun H => ((H ∩ A).card : ℝ))
    (g := fun H => (G.m : ℝ) + (paddedProject T hT H).card) hw.1 (fun a ha =>
    show ((a.1 ∩ A).card : ℝ) ≤ (G.m : ℝ) + (paddedProject T hT a.1).card by
      exact_mod_cast padded_match_card T hT a.1 (hH a ha))
  rw [hFilter,mean_add,mean_const,hw.2,Rat.cast_one,one_mul] at hPoint
  rw [mean_paddedProjectMix]
  linarith

end WeightedECSS.Graph
