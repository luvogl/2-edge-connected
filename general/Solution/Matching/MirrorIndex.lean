module

public import Solution.Matching.Mirror
public import Solution.Graph.BidirectedIndex
public import Solution.Optimization.ExactLP.Model
import Mathlib.Tactic

/-! Order the two copies and the slack labels for the exact matching routines. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def mirrorVertexIndex (G : Graph) : MirrorVertex G ≃ Fin (G.n+G.n) :=
  { toFun := fun a => if a.2 then a.1.natAdd G.n else a.1.castAdd G.n
    invFun := fun i => Sum.elim (fun v => (v,false)) (fun v => (v,true)) (finSumFinEquiv.symm i)
    left_inv := by
      rintro ⟨v,b⟩
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd,Sum.elim_inl,Sum.elim_inr]
    right_inv := by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro v
        simp only [finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,Bool.false_eq_true,ite_false]
      · intro v
        simp only [finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,ite_true] }

@[expose] def mirrorLabelIndex (G : Graph) : MirrorLabel G ≃ Fin (G.m+G.m+G.n) :=
  (Equiv.sumCongr G.bidirectedArc.symm (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem mirrorLabelIndex_castAdd (G : Graph) (e : Fin (G.m+G.m)) :
    (mirrorLabelIndex G).symm (e.castAdd G.n) = Sum.inl (G.bidirectedArc e) := by
  rw [mirrorLabelIndex,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem mirrorLabelIndex_natAdd (G : Graph) (v : V G) :
    (mirrorLabelIndex G).symm (v.natAdd (G.m+G.m)) = Sum.inr v := by
  rw [mirrorLabelIndex,Equiv.symm_trans_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

@[expose] def indexedMirrorEnds (G : Graph) (e : Fin (G.m+G.m+G.n)) :
    Fin (G.n+G.n) × Fin (G.n+G.n) :=
  let v := mirrorEnds G ((mirrorLabelIndex G).symm e)
  (mirrorVertexIndex G v.1,mirrorVertexIndex G v.2)

theorem indexedMirrorEnds_ne (G : Graph) (h : ∀ e, (G.ends e).1 ≠ (G.ends e).2)
    (e : Fin (G.m+G.m+G.n)) : (indexedMirrorEnds G e).1 ≠ (indexedMirrorEnds G e).2 :=
  fun he => mirrorEnds_ne G h _ ((mirrorVertexIndex G).injective he)

@[expose] def mirrorInstance (G : Graph) (hn : 0 < G.n) (h : ∀ e, (G.ends e).1 ≠ (G.ends e).2) : ExactLP.Instance :=
  { n := G.n+G.n
    m := G.m+G.m+G.n
    f := 0
    two_vertices := by omega
    link := indexedMirrorEnds G
    link_loopless := indexedMirrorEnds_ne G h
    free := Fin.elim0
    forest := fun e => e.elim0 }

theorem indexedMirrorEnds_ofFn (G : Graph) {α : Type}
    (f : Fin (G.n+G.n) × Fin (G.n+G.n) → α) :
    List.ofFn (f ∘ indexedMirrorEnds G) =
      (List.ofFn fun e : E G => f (((G.ends e).1).castAdd G.n,((G.ends e).2).castAdd G.n)) ++
      (List.ofFn fun e : E G => f (((G.ends e).1).natAdd G.n,((G.ends e).2).natAdd G.n)) ++
      (List.ofFn fun v : V G => f (v.castAdd G.n,v.natAdd G.n)) := by
  let l (e : E G) := f (((G.ends e).1).castAdd G.n,((G.ends e).2).castAdd G.n)
  let r (e : E G) := f (((G.ends e).1).natAdd G.n,((G.ends e).2).natAdd G.n)
  let c (v : V G) := f (v.castAdd G.n,v.natAdd G.n)
  let body := Fin.append (Fin.append l r) c
  have he : List.ofFn body = List.ofFn l ++ List.ofFn r ++ List.ofFn c := by
    simp only [body,List.ofFn_fin_append]
  change List.ofFn _ = List.ofFn l ++ List.ofFn r ++ List.ofFn c
  rw [← he]
  apply congrArg List.ofFn
  funext e
  refine Fin.addCases ?_ ?_ e
  · intro j
    simp only [indexedMirrorEnds,mirrorLabelIndex_castAdd,Function.comp_def,body,Fin.append_left]
    refine Fin.addCases ?_ ?_ j
    · intro a
      simp only [Graph.bidirectedArc_castAdd,mirrorEnds,mirrorVertexIndex,Equiv.coe_fn_mk,Bool.false_eq_true,ite_false,
        Fin.append_left,l]
    · intro a
      simp only [Graph.bidirectedArc_natAdd,mirrorEnds,mirrorVertexIndex,Equiv.coe_fn_mk,ite_true,
        Fin.append_right,r]
  · intro v
    simp only [indexedMirrorEnds,mirrorLabelIndex_natAdd,
      Function.comp_def,body,Fin.append_right,mirrorEnds,mirrorVertexIndex,Equiv.coe_fn_mk,Bool.false_eq_true,ite_false,ite_true,c]

end WeightedECSS
