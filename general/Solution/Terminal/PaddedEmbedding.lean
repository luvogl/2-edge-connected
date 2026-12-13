module

public import Solution.Terminal.PaddedGadget
public import Solution.Terminal.GadgetMatching
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Identify the active vertices and labels inside the fixed-layout gadget. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal)

theorem terminalSlot_bound (hT : G.terminalOK T) (v : TerminalBlock T) :
    T.demand v ≤ 2 := by rcases (hT.1 _ v.property).2.1 with h | h <;> omega

@[expose] def paddedVertex (hT : G.terminalOK T) : TerminalGadgetVertex T → Fin (paddedGadgetVertices T)
  | .inl ⟨v,j⟩ => paddedSlot T (terminalBlockIndex T v).castSucc (j.castLE (terminalSlot_bound T hT v))
  | .inr (e,b) => paddedPrivate T e b

@[expose] def paddedActiveLabel (hT : G.terminalOK T) : TerminalGadgetLabel T hT → Fin (G.m*5)
  | .inl e => paddedLabel e 0
  | .inr ⟨(e,b),j⟩ => paddedLabel e (paddedAttachmentIndex b (j.castLE (terminalSlot_bound T hT (G.terminalPort T hT e b))))

theorem paddedVertex_injective (hT : G.terminalOK T) : Function.Injective (paddedVertex T hT) := by
  intro u v hv
  have he := congrArg Fin.val hv
  rcases u with ⟨a,i⟩ | ⟨e,b⟩ <;> rcases v with ⟨c,j⟩ | ⟨f,d⟩
  · have hi := (i.castLE (terminalSlot_bound T hT a)).isLt
    have hj := (j.castLE (terminalSlot_bound T hT c)).isLt
    simp only [paddedVertex,paddedSlot,Fin.val_castSucc,Fin.val_castLE] at he hi hj
    have hac : a = c := terminalBlockIndex_injective T (Fin.ext (by omega))
    subst c
    have hij : i = j := Fin.ext (by omega)
    simp only [hij]
  · have ha := (terminalBlockIndex T a).isLt
    have hi := (i.castLE (terminalSlot_bound T hT a)).isLt
    simp only [paddedVertex,paddedPrivate,paddedSlot,Fin.val_castSucc,Fin.val_castLE] at he hi
    omega
  · have hc := (terminalBlockIndex T c).isLt
    have hj := (j.castLE (terminalSlot_bound T hT c)).isLt
    simp only [paddedVertex,paddedPrivate,paddedSlot,Fin.val_castSucc,Fin.val_castLE] at he hj
    omega
  · have he' : (e : E G) = f := Fin.ext (by
      cases b <;> cases d <;> simp only [paddedVertex,paddedPrivate,Bool.false_eq_true,ite_true,ite_false] at he <;> omega)
    have hef : e = f := Subtype.ext he'
    subst f
    have hbd : b = d := by
      cases b <;> cases d <;> simp_all [paddedVertex,paddedPrivate]
    simp only [hbd]

theorem paddedActiveLabel_injective (hT : G.terminalOK T) : Function.Injective (paddedActiveLabel T hT) := by
  intro u v hv
  rcases u with e | ⟨⟨e,b⟩,i⟩ <;> rcases v with f | ⟨⟨f,d⟩,j⟩
  · have hc := finProdFinEquiv.injective hv
    have he : e = f := Subtype.ext (congrArg Prod.fst hc)
    simp only [he]
  · have hc := finProdFinEquiv.injective hv
    have hn := congrArg (fun p : E G × Fin 5 => p.2.val) hc
    change 0 = (paddedAttachmentIndex d (j.castLE _)).val at hn
    cases d <;> simp only [paddedAttachmentIndex,Bool.false_eq_true,ite_true,ite_false,Fin.val_castLE] at hn <;> omega
  · have hc := finProdFinEquiv.injective hv
    have hn := congrArg (fun p : E G × Fin 5 => p.2.val) hc
    change (paddedAttachmentIndex b (i.castLE _)).val = 0 at hn
    cases b <;> simp only [paddedAttachmentIndex,Bool.false_eq_true,ite_true,ite_false,Fin.val_castLE] at hn <;> omega
  · have hc := finProdFinEquiv.injective hv
    have hn := congrArg (fun p : E G × Fin 5 => p.2.val) hc
    have he : e = f := Subtype.ext (congrArg Prod.fst hc)
    subst f
    have hi := (i.castLE (terminalSlot_bound T hT (G.terminalPort T hT e b))).isLt
    have hj := (j.castLE (terminalSlot_bound T hT (G.terminalPort T hT e d))).isLt
    have hbd : b = d := by
      cases b <;> cases d <;> simp only [paddedActiveLabel,paddedAttachmentIndex,Fin.val_castLE,
        Bool.false_eq_true,ite_false,ite_true] at hn hi hj ⊢ <;> omega
    subst d
    have hij : i = j := Fin.ext (by simp only [paddedActiveLabel,paddedAttachmentIndex,Fin.val_castLE] at hn; omega)
    simp only [hij]

@[expose] def paddedVertexEmbedding (hT : G.terminalOK T) :
    TerminalGadgetVertex T ↪ Fin (paddedGadgetVertices T) :=
  ⟨paddedVertex T hT,paddedVertex_injective T hT⟩

@[expose] def paddedLabelEmbedding (hT : G.terminalOK T) :
    TerminalGadgetLabel T hT ↪ E (paddedGadget T hT) :=
  ⟨paddedActiveLabel T hT,paddedActiveLabel_injective T hT⟩

theorem padded_active_ends (hT : G.terminalOK T) (a : TerminalGadgetLabel T hT) :
    paddedGadgetEnds T hT (paddedActiveLabel T hT a) =
      let ends := G.terminalGadgetEnds T hT a
      (paddedVertex T hT ends.1,paddedVertex T hT ends.2) := by
  rcases a with e | ⟨⟨e,b⟩,i⟩
  · exact paddedEnds_center T hT e
  · simp only [paddedActiveLabel,paddedEnds_attachment,terminalGadgetEnds,paddedVertex,paddedPortIndex,e.property,dite_true]

theorem padded_active_weight (hT : G.terminalOK T) (y : Guide G) (a : TerminalGadgetLabel T hT) :
    paddedGadgetPoint T hT y (paddedActiveLabel T hT a) = G.terminalGadgetWeight T hT y a := by
  rcases a with e | ⟨⟨e,b⟩,i⟩
  · exact paddedPoint_central T hT y e
  · simp only [paddedActiveLabel,paddedPoint_attachment,Fin.val_castLE,e.property,dite_true,i.isLt,ite_true,terminalGadgetWeight]

@[expose] def paddedActiveShore (hT : G.terminalOK T) (S : Shore (paddedGadget T hT)) :
    Finset (TerminalGadgetVertex T) :=
  S.preimage (paddedVertex T hT) (paddedVertex_injective T hT).injOn

@[simp] theorem paddedActiveShore_mem (hT : G.terminalOK T) (S : Shore (paddedGadget T hT))
    (v : TerminalGadgetVertex T) : v ∈ paddedActiveShore T hT S ↔ paddedVertex T hT v ∈ S := mem_preimage

@[expose] def paddedActiveMatching (hT : G.terminalOK T) (H : Edges (paddedGadget T hT)) :
    Finset (TerminalGadgetLabel T hT) :=
  H.preimage (paddedActiveLabel T hT) (paddedActiveLabel_injective T hT).injOn

theorem padded_active_matching (hT : G.terminalOK T) (H : Edges (paddedGadget T hT))
    (hH : ∀ z, (paddedGadget T hT).degree H z ≤ 1) :
    TerminalGadgetMatching T hT (paddedActiveMatching T hT H) := by
  intro a
  let K := gadgetIncident T hT (paddedActiveMatching T hT H) a
  have hsub : K.map (paddedLabelEmbedding T hT) ⊆ (paddedGadget T hT).cut H {paddedVertex T hT a} := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    have hh := mem_filter.mp he
    have hcross : ¬ ((G.terminalGadgetEnds T hT e).1 = a ↔ (G.terminalGadgetEnds T hT e).2 = a) := hh.2
    apply ((paddedGadget T hT).mem_cut_iff H {paddedVertex T hT a} (paddedLabelEmbedding T hT e)).mpr
    refine ⟨mem_preimage.mp hh.1,?_⟩
    change ¬ ((paddedGadgetEnds T hT (paddedActiveLabel T hT e)).1 ∈ {paddedVertex T hT a} ↔
      (paddedGadgetEnds T hT (paddedActiveLabel T hT e)).2 ∈ {paddedVertex T hT a})
    rw [padded_active_ends]
    intro he
    apply hcross
    refine ⟨fun h => ?_,fun h => ?_⟩
    · apply paddedVertex_injective T hT
      exact mem_singleton.mp (he.mp (mem_singleton.mpr (congrArg (paddedVertex T hT) h)))
    · apply paddedVertex_injective T hT
      exact mem_singleton.mp (he.mpr (mem_singleton.mpr (congrArg (paddedVertex T hT) h)))
  have h := (card_le_card hsub).trans (hH (paddedVertex T hT a))
  simpa only [K,card_map] using h

end WeightedECSS.Graph
