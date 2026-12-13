module

public import Solution.Terminal.PaddedEmbedding
public import Solution.Terminal.GadgetCutCases
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Account for the active gadget, forced extra middle edges, and unused slots. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal)

@[expose] def paddingLabel (hT : G.terminalOK T) :
    {e : E G // e ∉ T.labels} ↪ E (paddedGadget T hT) :=
  ⟨fun e => paddedLabel e.val 0,fun _ _ h => Subtype.ext (congrArg Prod.fst (finProdFinEquiv.injective h))⟩

@[expose] def positiveGadgetLabels (hT : G.terminalOK T) : Edges (paddedGadget T hT) :=
  univ.map (paddedLabelEmbedding T hT) ∪ univ.map (paddingLabel T hT)

theorem padded_label_disjoint (hT : G.terminalOK T) :
    Disjoint (univ.map (paddedLabelEmbedding T hT)) (univ.map (paddingLabel T hT)) := by
  apply disjoint_left.mpr
  intro i h1 h2
  obtain ⟨a,_,rfl⟩ := mem_map.mp h1
  obtain ⟨b,_,hEq⟩ := mem_map.mp h2
  rcases a with e | ⟨⟨e,side⟩,j⟩
  · have he : b.val = e.val := congrArg Prod.fst (finProdFinEquiv.injective hEq)
    exact b.property (he.symm ▸ e.property)
  · have he : b.val = e.val := congrArg Prod.fst (finProdFinEquiv.injective hEq)
    exact b.property (he.symm ▸ e.property)

theorem padded_weight_outside (hT : G.terminalOK T) (y : Guide G) (i : E (paddedGadget T hT))
    (hi : i ∉ positiveGadgetLabels T hT) : paddedGadgetPoint T hT y i = 0 := by
  let ej := finProdFinEquiv.symm i
  have he : paddedLabel ej.1 ej.2 = i := finProdFinEquiv.apply_symm_apply _
  have hn : ej.2 ≠ 0 := by
    intro hz
    rw [hz] at he
    by_cases h : ej.1 ∈ T.labels
    · exact hi (mem_union_left _ (mem_map.mpr ⟨Sum.inl ⟨ej.1,h⟩,mem_univ _,he⟩))
    · exact hi (mem_union_right _ (mem_map.mpr ⟨⟨ej.1,h⟩,mem_univ _,he⟩))
  by_cases h : ej.1 ∈ T.labels
  · let e : TerminalLabel T := ⟨ej.1,h⟩
    let b := decide (3 ≤ ej.2.val)
    let k := (ej.2.val-1)%2
    have hk : ¬ k < T.demand (G.terminalPort T hT e b) := by
      intro hk
      let j : Fin (T.demand (G.terminalPort T hT e b)) := ⟨k,hk⟩
      have hKind : paddedAttachmentIndex b (j.castLE (terminalSlot_bound T hT _)) = ej.2 := by
        apply Fin.ext
        have hK := ej.2.isLt
        have hPos : 0 < ej.2.val := Nat.pos_of_ne_zero (fun hz => hn (Fin.ext hz))
        by_cases hB : 3 ≤ ej.2.val
        · simp only [paddedAttachmentIndex,b,decide_eq_true hB,ite_true,Fin.val_castLE,j,k]
          omega
        · simp only [paddedAttachmentIndex,b,decide_eq_false hB,Bool.false_eq_true,ite_false,Fin.val_castLE,j,k]
          omega
      exact hi (mem_union_left _ (mem_map.mpr ⟨Sum.inr ⟨(e,b),j⟩,mem_univ _,by
        change paddedLabel e.val (paddedAttachmentIndex b (j.castLE _)) = i
        rw [hKind]
        exact he⟩))
    change (if ej.2 = 0 then 1-y ej.1 else if he : ej.1 ∈ T.labels then
      if k < T.demand (G.terminalPort T hT ⟨ej.1,he⟩ b) then y ej.1 / T.demand (G.terminalPort T hT ⟨ej.1,he⟩ b) else 0 else 0) = _
    simp only [hn,ite_false,h,dite_true]
    exact ite_eq_right hk
  · change (if ej.2 = 0 then 1-y ej.1 else if he : ej.1 ∈ T.labels then _ else 0) = _
    simp only [hn,ite_false,h,dite_false]

private theorem sum_active_and_padding (hT : G.terminalOK T) (f : E (paddedGadget T hT) → ℚ)
    (h : ∀ i ∉ positiveGadgetLabels T hT, f i = 0) :
    (∑ i, f i) = (∑ j, f (paddedLabelEmbedding T hT j)) + ∑ j, f (paddingLabel T hT j) := by
  rw [← sum_map,← sum_map,← sum_union (padded_label_disjoint T hT)]
  exact (sum_subset (subset_univ _) (fun i _ hi => h i hi)).symm

theorem padded_total_mass (hT : G.terminalOK T) (y : Guide G) (hy : ∀ e ∉ T.labels, y e = 0) :
    (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y) univ = G.m + G.matchMass y T.labels := by
  unfold matchMass
  rw [sum_active_and_padding T hT _ (padded_weight_outside T hT y)]
  have hActive (a : TerminalGadgetLabel T hT) :
      paddedGadgetPoint T hT y (paddedLabelEmbedding T hT a) = G.terminalGadgetWeight T hT y a :=
    padded_active_weight T hT y a
  have hExtra (e : {e : E G // e ∉ T.labels}) : paddedGadgetPoint T hT y (paddingLabel T hT e) = 1 := by
    change paddedGadgetPoint T hT y (paddedLabel e.val 0) = _
    simp only [paddedPoint_central,hy e.val e.property,sub_zero]
  simp only [hActive,terminal_gadget_mass,hExtra,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have hCard : Fintype.card {e : E G // e ∉ T.labels} = G.m - T.labels.card := by
    rw [show Fintype.card {e : E G // e ∉ T.labels} = T.labelsᶜ.card by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_compl.symm)),card_compl,Fintype.card_fin]
  have hLe : T.labels.card ≤ G.m := by simpa only [Fintype.card_fin] using card_le_univ T.labels
  rw [hCard,Nat.cast_sub hLe]
  unfold matchMass
  ring

@[expose] def paddedExtraCrosses (T : G.Terminal) (S : Finset (Fin (paddedGadgetVertices T)))
    (e : {e : E G // e ∉ T.labels}) : Prop :=
  ¬ (paddedPrivate T e.val false ∈ S ↔ paddedPrivate T e.val true ∈ S)

theorem padded_cut_mass (hT : G.terminalOK T) (y : Guide G) (hy : ∀ e ∉ T.labels, y e = 0)
    (S : Shore (paddedGadget T hT)) :
    (paddedGadget T hT).matchMass (paddedGadgetPoint T hT y) ((paddedGadget T hT).cut univ S) =
      G.terminalGadgetCut T hT y (paddedActiveShore T hT S) +
        ((univ.filter fun e => paddedExtraCrosses T S e).card : ℚ) := by
  let Q := paddedGadget T hT
  let w := paddedGadgetPoint T hT y
  let f (i : E Q) := if i ∈ Q.cut univ S then w i else 0
  have hFilter : Q.matchMass w (Q.cut univ S) = ∑ i, f i := by
    unfold matchMass f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  change Q.matchMass w (Q.cut univ S) = _
  rw [hFilter,sum_active_and_padding T hT f (fun i hi => by simp [f,w,padded_weight_outside T hT y i hi])]
  have hActive (a : TerminalGadgetLabel T hT) :
      f (paddedLabelEmbedding T hT a) =
        if ¬ ((G.terminalGadgetEnds T hT a).1 ∈ paddedActiveShore T hT S ↔
          (G.terminalGadgetEnds T hT a).2 ∈ paddedActiveShore T hT S)
        then G.terminalGadgetWeight T hT y a else 0 := by
    have hm : (paddedLabelEmbedding T hT a) ∈ Q.cut univ S ↔
        ¬ ((G.terminalGadgetEnds T hT a).1 ∈ paddedActiveShore T hT S ↔
          (G.terminalGadgetEnds T hT a).2 ∈ paddedActiveShore T hT S) := by
      simp only [Q.mem_cut_iff,mem_univ,true_and]
      change ¬ ((paddedGadgetEnds T hT (paddedActiveLabel T hT a)).1 ∈ S ↔
        (paddedGadgetEnds T hT (paddedActiveLabel T hT a)).2 ∈ S) ↔ _
      rw [padded_active_ends]
      simp only [paddedActiveShore_mem]
    simp only [f,hm,w]
    split
    · exact padded_active_weight T hT y a
    · rfl
  have hExtra (e : {e : E G // e ∉ T.labels}) : f (paddingLabel T hT e) =
      if paddedExtraCrosses T S e then 1 else 0 := by
    have hm : (paddingLabel T hT e) ∈ Q.cut univ S ↔ paddedExtraCrosses T S e := by
      simp only [Q.mem_cut_iff,mem_univ,true_and]
      change ¬ ((paddedGadgetEnds T hT (paddedLabel e.val 0)).1 ∈ S ↔
        (paddedGadgetEnds T hT (paddedLabel e.val 0)).2 ∈ S) ↔ _
      rw [paddedEnds_center]
      rfl
    have hw : w (paddingLabel T hT e) = 1 := by
      change paddedGadgetPoint T hT y (paddedLabel e.val 0) = _
      simp [paddedPoint_central,hy e.val e.property]
    simp only [f,hm,hw]
  simp only [hActive,hExtra,terminalGadgetCut,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

end WeightedECSS.Graph
