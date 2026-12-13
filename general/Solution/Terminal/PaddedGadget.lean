module

public import Solution.Terminal.TableEncoding
public import Solution.Terminal.SlotGadget
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! Give the gadget a fixed label layout for its machine encoding. -/

public section
noncomputable section
set_option autoImplicit false
open Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable {G : Graph} (T : G.Terminal)

@[expose] def terminalBlockIndex (v : TerminalBlock T) : Fin (G.orderedTerminals T).length :=
  ⟨(G.orderedTerminals T).idxOf v.val,List.idxOf_lt_length_iff.mpr ((G.orderedTerminals_mem T v.val).mpr v.property)⟩

theorem terminalBlockIndex_get (v : TerminalBlock T) :
    (G.orderedTerminals T).get (terminalBlockIndex T v) = v.val := List.idxOf_get _

theorem terminalBlockIndex_injective : Function.Injective (terminalBlockIndex T) := by
  intro v w h
  apply Subtype.ext
  rw [← terminalBlockIndex_get T v,← terminalBlockIndex_get T w,h]

@[expose] def paddedGadgetVertices : ℕ := 2*((G.orderedTerminals T).length+1+G.m)

@[expose] def paddedSlot (i : Fin ((G.orderedTerminals T).length+1)) (j : Fin 2) : Fin (paddedGadgetVertices T) :=
  ⟨2*i.val+j.val,by have hi := i.isLt; have hj := j.isLt; unfold paddedGadgetVertices; omega⟩

@[expose] def paddedPrivate (e : E G) (b : Bool) : Fin (paddedGadgetVertices T) :=
  ⟨2*((G.orderedTerminals T).length+1+e.val)+(if b then 1 else 0),by
    have he := e.isLt
    unfold paddedGadgetVertices
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

@[expose] def paddedPortIndex (hT : G.terminalOK T) (e : E G) (b : Bool) :
    Fin ((G.orderedTerminals T).length+1) :=
  if he : e ∈ T.labels then (terminalBlockIndex T (G.terminalPort T hT ⟨e,he⟩ b)).castSucc else Fin.last _

@[expose] def paddedAttachmentIndex (b : Bool) (j : Fin 2) : Fin 5 :=
  ⟨(if b then 3 else 1)+j.val,by have h := j.isLt; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

@[expose] def paddedLabel (e : E G) (j : Fin 5) : Fin (G.m*5) := finProdFinEquiv (e,j)

@[expose] def paddedGadgetEnds (hT : G.terminalOK T) (i : Fin (G.m*5)) :
    Fin (paddedGadgetVertices T) × Fin (paddedGadgetVertices T) :=
  let ej := finProdFinEquiv.symm i
  if ej.2 = 0 then (paddedPrivate T ej.1 false,paddedPrivate T ej.1 true)
  else
    let b := decide (3 ≤ ej.2.val)
    let k : Fin 2 := ⟨(ej.2.val-1)%2,Nat.mod_lt _ (by decide)⟩
    (paddedPrivate T ej.1 b,paddedSlot T (paddedPortIndex T hT ej.1 b) k)

theorem paddedGadgetEnds_loopless (hT : G.terminalOK T) (i : Fin (G.m*5)) :
    (paddedGadgetEnds T hT i).1 ≠ (paddedGadgetEnds T hT i).2 := by
  let ej := finProdFinEquiv.symm i
  by_cases hz : ej.2 = 0
  · intro h
    simp only [paddedGadgetEnds,← show ej = finProdFinEquiv.symm i from rfl,hz,ite_true] at h
    have he := congrArg Fin.val h
    simp only [paddedPrivate,Bool.false_eq_true,ite_false,ite_true] at he
    omega
  · intro h
    simp only [paddedGadgetEnds,← show ej = finProdFinEquiv.symm i from rfl,hz,ite_false] at h
    have he := congrArg Fin.val h
    simp only [paddedPrivate,paddedSlot] at he
    have hi := (paddedPortIndex T hT ej.1 (decide (3 ≤ ej.2.val))).isLt
    have hm : (ej.2.val-1)%2 < 2 := Nat.mod_lt _ (by decide)
    omega

@[reducible, expose] def paddedGadget (hT : G.terminalOK T) : Graph :=
  ⟨paddedGadgetVertices T,G.m*5,paddedGadgetEnds T hT,fun _ => 0,fun _ => le_rfl⟩

@[expose] def paddedGadgetPoint (hT : G.terminalOK T) (y : Guide G) : Guide (paddedGadget T hT) :=
  fun i =>
    let ej := finProdFinEquiv.symm i
    if ej.2 = 0 then 1-y ej.1 else
      if he : ej.1 ∈ T.labels then
        let b := decide (3 ≤ ej.2.val)
        let v := G.terminalPort T hT ⟨ej.1,he⟩ b
        if (ej.2.val-1)%2 < T.demand v then y ej.1 / T.demand v else 0
      else 0

theorem paddedPoint_central (hT : G.terminalOK T) (y : Guide G) (e : E G) :
    paddedGadgetPoint T hT y (paddedLabel e 0) = 1-y e := by
  simp only [paddedGadgetPoint,paddedLabel,Equiv.symm_apply_apply,ite_true]

theorem paddedEnds_center (hT : G.terminalOK T) (e : E G) :
    paddedGadgetEnds T hT (paddedLabel e 0) = (paddedPrivate T e false,paddedPrivate T e true) := by
  simp only [paddedGadgetEnds,paddedLabel,Equiv.symm_apply_apply,ite_true]

private theorem padded_index_decoding (b : Bool) (j : Fin 2) :
    paddedAttachmentIndex b j ≠ 0 ∧ decide (3 ≤ (paddedAttachmentIndex b j).val) = b ∧
      ((paddedAttachmentIndex b j).val-1)%2 = j.val := by
  have hj := j.isLt
  have h0 : (0 : Fin 5).val = 0 := rfl
  cases b <;> simp only [paddedAttachmentIndex,Bool.false_eq_true,ite_false,ite_true,h0,ne_eq,
    Fin.val_inj.symm,decide_eq_false_iff_not,decide_eq_true_eq] <;> omega

theorem paddedEnds_attachment (hT : G.terminalOK T) (e : E G) (b : Bool) (j : Fin 2) :
    paddedGadgetEnds T hT (paddedLabel e (paddedAttachmentIndex b j)) =
      (paddedPrivate T e b,paddedSlot T (paddedPortIndex T hT e b) j) := by
  obtain ⟨hn,hb,hj⟩ := padded_index_decoding b j
  simp only [paddedGadgetEnds,paddedLabel,Equiv.symm_apply_apply,hn,ite_false,hb,hj,Fin.eta]

theorem paddedPoint_attachment (hT : G.terminalOK T) (y : Guide G) (e : E G) (b : Bool) (j : Fin 2) :
    paddedGadgetPoint T hT y (paddedLabel e (paddedAttachmentIndex b j)) =
      if he : e ∈ T.labels then
        let v := G.terminalPort T hT ⟨e,he⟩ b
        if j.val < T.demand v then y e / T.demand v else 0
      else 0 := by
  obtain ⟨hn,hb,hj⟩ := padded_index_decoding b j
  simp only [paddedGadgetPoint,paddedLabel,Equiv.symm_apply_apply,hn,ite_false,hb,hj]

end WeightedECSS.Graph
