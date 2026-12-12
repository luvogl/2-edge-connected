module

public import Solution.Optimization.LPFields
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.EdgeEndpoints
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.WordTransforms
import Solution.Optimization.RationalArithmetic

/-! Encode a two-coordinate linear equation as a pair of inequalities. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

@[expose] def twoTermCoeff {n : ℕ} (i j : Fin n) (a b : ℚ) (k : Fin n) : ℚ :=
  if k = i then a else if k = j then b else 0

@[expose] def twoTermEquation {n : ℕ} (i j : Fin n) (a b c : ℚ) : List (ℚ × List ℚ) :=
  [(c,List.ofFn (twoTermCoeff i j a b)),(-c,List.ofFn (twoTermCoeff i j (-a) (-b)))]

lemma twoTermEquation_rectangular {n : ℕ} (i j : Fin n) (a b c : ℚ) (r : ℚ × List ℚ)
    (hr : r ∈ twoTermEquation i j a b c) : r.2.length = n := by
  simp only [twoTermEquation,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl <;> simp

lemma twoTermEquation_holds_iff {n : ℕ} (i j : Fin n) (hne : i ≠ j) (a b c : ℚ) (p : List ℚ)
    (hp : p.length = n) :
    (∀ r ∈ twoTermEquation i j a b c, r.1 ≤ lpDot r.2 p) ↔
      a * p[i.val]?.getD 0 + b * p[j.val]?.getD 0 = c := by
  let x (k : Fin n) := p[k.val]?.getD 0
  have hOf : List.ofFn x = p := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hp.symm
    · intro k hk hkp
      simp only [List.getElem_ofFn,x,List.getElem?_eq_getElem hkp,Option.getD_some]
  have hDot (u v : ℚ) : lpDot (List.ofFn (twoTermCoeff i j u v)) p = u*x i+v*x j := by
    rw [← hOf,lpDot_ofFn]
    calc
      _ = ∑ k : Fin n, ((if k = i then u*x k else 0) + (if k = j then v*x k else 0)) := by
        apply sum_congr rfl
        intro k _
        by_cases he : k = i
        · subst k
          simp [twoTermCoeff,hne]
        · simp [twoTermCoeff,he,ite_mul]
      _ = _ := by simp [sum_add_distrib]
  constructor
  · intro h
    have h₁ := h _ (List.mem_cons_self : (c,List.ofFn (twoTermCoeff i j a b)) ∈ twoTermEquation i j a b c)
    have h₂ := h _ (List.mem_cons_of_mem _ List.mem_cons_self :
      (-c,List.ofFn (twoTermCoeff i j (-a) (-b))) ∈ twoTermEquation i j a b c)
    simp only [hDot,neg_mul] at h₁ h₂
    change a*x i+b*x j = c
    linarith
  · intro h r hr
    change a*x i+b*x j = c at h
    simp only [twoTermEquation,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl
    · exact h.symm.trans_le (hDot a b).symm.le
    · rw [hDot,neg_mul,neg_mul]
      linarith

@[expose] def twoTermRowConfig {n : ℕ} (i j : Fin n) (a b : ℚ) : Word :=
  frameWord (List.replicate i.val true) (frameWord (List.replicate j.val true) (frameWord (ratWord a) (ratWord b)))

private noncomputable def twoTermAt : Machine :=
  let k := Machine.contextUnaryField
  let args := Machine.takeFramePayload
  let i := args.compose Machine.contextUnaryField
  let rest := args.compose Machine.takeFramePayload
  let j := rest.compose Machine.contextUnaryField
  let coeffs := rest.compose Machine.takeFramePayload
  let a := coeffs.compose Machine.keepFrameContext
  let b := coeffs.compose Machine.takeFramePayload
  let z := Machine.mapWord (fun _ => []) (ratWord 0)
  (k.equalUnaryQuery i).chooseQuery a ((k.equalUnaryQuery j).chooseQuery b z)

private lemma runs_twoTermAt {n : ℕ} (i j k : Fin n) (a b : ℚ) :
    twoTermAt.runs (frameWord (List.replicate k.val true) (twoTermRowConfig i j a b)) (ratWord (twoTermCoeff i j a b k)) := by
  let I := List.replicate i.val true
  let J := List.replicate j.val true
  let K := List.replicate k.val true
  let coeffs := frameWord (ratWord a) (ratWord b)
  let rest := frameWord J coeffs
  let args := twoTermRowConfig i j a b
  let w := frameWord K args
  have hk := Machine.runs_contextUnaryField k.val args
  have h := Machine.runs_takeFramePayload K args
  have hi := Machine.runs_compose _ _ _ _ _ h (Machine.runs_contextUnaryField i.val rest)
  have hr := Machine.runs_compose _ _ _ _ _ h (Machine.runs_takeFramePayload I rest)
  have hj := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_contextUnaryField j.val coeffs)
  have hc := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload J coeffs)
  have ha := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_keepFrameContext (ratWord a) (ratWord b))
  have hb := Machine.runs_compose _ _ _ _ _ hc (Machine.runs_takeFramePayload (ratWord a) (ratWord b))
  have hz := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hz
  have hki := Machine.runs_equalUnaryQuery _ _ hk hi
  have hkj := Machine.runs_equalUnaryQuery _ _ hk hj
  simp only [Fin.val_inj] at hki hkj
  apply Machine.runs_chooseQuery _ _ _ hki
  · intro he
    simpa only [twoTermCoeff,ite_eq_left (of_decide_eq_true he)] using ha
  · intro he
    rw [twoTermCoeff,ite_eq_right (of_decide_eq_false he)]
    apply Machine.runs_chooseQuery _ _ _ hkj
    · intro hf
      simpa only [ite_eq_left (of_decide_eq_true hf)] using hb
    · intro hf
      simpa only [ite_eq_right (of_decide_eq_false hf)] using hz

@[expose] def twoTermEquationWord {n : ℕ} (i j : Fin n) (a b c : ℚ) : Word :=
  frameWord (List.replicate n true) (frameWord (ratWord c) (twoTermRowConfig i j a b))

private noncomputable def signedField (neg : Bool) (f : Machine) : Machine :=
  if neg then
    ((Machine.mapWord (fun _ => []) (ratWord 0)).pairOutput f).compose Machine.subtractRat
  else f

private lemma runs_signedField (neg : Bool) (f : Machine) (w : Word) (a : ℚ) (h : f.runs w (ratWord a)) :
    (signedField neg f).runs w (ratWord (if neg then -a else a)) := by
  cases neg
  · exact h
  · have hz := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
    rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hz
    have h' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hz h) (Machine.runs_subtractRat 0 a)
    simpa only [signedField,ite_true,zero_sub] using h'

private noncomputable def twoTermRow (neg : Bool) : Machine :=
  let n := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let c := signedField neg (args.compose Machine.keepFrameContext)
  let rest := args.compose Machine.takeFramePayload
  let i := rest.compose Machine.keepFrameContext
  let after := rest.compose Machine.takeFramePayload
  let j := after.compose Machine.keepFrameContext
  let coeffs := after.compose Machine.takeFramePayload
  let a := signedField neg (coeffs.compose Machine.keepFrameContext)
  let b := signedField neg (coeffs.compose Machine.takeFramePayload)
  let input := n.pairOutput (i.pairOutput (j.pairOutput (a.pairOutput b)))
  c.concatOutput (input.compose (Machine.indexedBatch twoTermAt))

private lemma runs_twoTermRow {n : ℕ} (neg : Bool) (i j : Fin n) (a b c : ℚ) :
    (twoTermRow neg).runs (twoTermEquationWord i j a b c)
      (RationalLP.rowWord (if neg then (-c,List.ofFn (twoTermCoeff i j (-a) (-b))) else (c,List.ofFn (twoTermCoeff i j a b)))) := by
  let I := List.replicate i.val true
  let J := List.replicate j.val true
  let N := List.replicate n true
  let coeffs := frameWord (ratWord a) (ratWord b)
  let rest := frameWord J coeffs
  let cfg := twoTermRowConfig i j a b
  let args := frameWord (ratWord c) cfg
  let w := twoTermEquationWord i j a b c
  have hn := Machine.runs_keepFrameContext N args
  have hd := Machine.runs_takeFramePayload N args
  have hc := runs_signedField neg _ w c (Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (ratWord c) cfg))
  have hCfg := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (ratWord c) cfg)
  have hi := Machine.runs_compose _ _ _ _ _ hCfg (Machine.runs_keepFrameContext I rest)
  have hr := Machine.runs_compose _ _ _ _ _ hCfg (Machine.runs_takeFramePayload I rest)
  have hj := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext J coeffs)
  have hf := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload J coeffs)
  have ha := runs_signedField neg _ w a (Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext (ratWord a) (ratWord b)))
  have hb := runs_signedField neg _ w b (Machine.runs_compose _ _ _ _ _ hf (Machine.runs_takeFramePayload (ratWord a) (ratWord b)))
  have hPrep := Machine.runs_pairOutput _ _ w _ _ hn
    (Machine.runs_pairOutput _ _ w _ _ hi (Machine.runs_pairOutput _ _ w _ _ hj (Machine.runs_pairOutput _ _ w _ _ ha hb)))
  have h := Machine.runs_indexedBatch twoTermAt n (twoTermRowConfig i j (if neg then -a else a) (if neg then -b else b)) _
    (fun k => runs_twoTermAt i j k _ _)
  have hOut := Machine.runs_concatOutput _ _ w _ _ hc (Machine.runs_compose _ _ _ _ _ hPrep h)
  cases neg <;> simpa only [twoTermRow,RationalLP.rowWord,ite_true,Bool.false_eq_true,ite_false,List.flatMap_def,List.map_ofFn,
    Function.comp_def] using hOut

noncomputable def Machine.twoTermEquation : Machine := (twoTermRow false).concatOutput (twoTermRow true)

theorem Machine.runs_twoTermEquation {n : ℕ} (i j : Fin n) (a b c : ℚ) :
    Machine.twoTermEquation.runs (twoTermEquationWord i j a b c) ((BoundedWeights.twoTermEquation i j a b c).flatMap RationalLP.rowWord) := by
  simpa only [Machine.twoTermEquation,BoundedWeights.twoTermEquation,List.flatMap_cons,List.flatMap_nil,List.append_nil,Bool.false_eq_true,ite_false,
    ite_true] using Machine.runs_concatOutput _ _ _ _ _ (runs_twoTermRow false i j a b c) (runs_twoTermRow true i j a b c)

end BoundedWeights
