module

public import Model
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sort

/-! Stable binary radix sorting of equal-width masks in lexicographic order. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def maskSortBit (i : ℕ) (w : Word) : Bool := w.reverse[i]?.getD false

@[expose] def maskSortPass (i : ℕ) (xs : List Word) : List Word :=
  xs.filter (fun w => !maskSortBit i w) ++ xs.filter (maskSortBit i)

@[expose] def maskSortSteps : ℕ → List Word → List Word
  | 0, xs => xs
  | i+1, xs => maskSortPass i (maskSortSteps i xs)

lemma maskSortPass_perm (i : ℕ) (xs : List Word) : (maskSortPass i xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons w xs ih =>
    cases hw : maskSortBit i w
    · simpa only [maskSortPass,List.filter_cons,hw,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,List.cons_append]
        using ih.cons w
    · simp only [maskSortPass,List.filter_cons,hw,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
      exact List.perm_middle.trans (ih.cons w)

lemma maskSortSteps_perm (i : ℕ) (xs : List Word) : (maskSortSteps i xs).Perm xs := by
  induction i with
  | zero => exact List.Perm.refl _
  | succ i ih => exact (maskSortPass_perm i (maskSortSteps i xs)).trans ih

private lemma maskSortDrop {width i : ℕ} (hi : i < width) {w : Word} (hw : w.length = width) :
    w.drop (width-(i+1)) = maskSortBit i w :: w.drop (width-i) := by
  have hr : i < w.reverse.length := by rwa [List.length_reverse,hw]
  have hj : width-(i+1) < w.length := by omega
  have hIndex : w.length - 1 - i = width-(i+1) := by omega
  have hTail : width-(i+1)+1 = width-i := by omega
  rw [maskSortBit,List.getElem?_eq_getElem hr,Option.getD_some,List.getElem_reverse hr,
    List.drop_eq_getElem_cons hj]
  simp only [hIndex,hTail]

private theorem maskSortSteps_pairwise {width i : ℕ} (hi : i ≤ width)
    (xs : List Word) (hw : ∀ w ∈ xs, w.length = width) :
    (maskSortSteps i xs).Pairwise (fun a b => a.drop (width-i) ≤ b.drop (width-i)) := by
  induction i with
  | zero =>
    change xs.Pairwise (fun a b => a.drop (width-0) ≤ b.drop (width-0))
    apply (List.pairwise_iff_getElem (R := fun a b : Word => a.drop (width-0) ≤ b.drop (width-0))).mpr
    intro j k hj hk _
    have hJ := hw xs[j] (List.getElem_mem _)
    have hK := hw xs[k] (List.getElem_mem _)
    simp only [Nat.sub_zero,List.drop_eq_nil_of_le hJ.le,List.drop_eq_nil_of_le hK.le,le_rfl]
  | succ i ih =>
    let ys := maskSortSteps i xs
    have hPrev : ys.Pairwise (fun a b => a.drop (width-i) ≤ b.drop (width-i)) := ih (by omega)
    have hWidth (w : Word) (h : w ∈ ys) : w.length = width := hw w ((maskSortSteps_perm i xs).mem_iff.mp h)
    have hPair (flag : Bool) : (ys.filter (fun w => maskSortBit i w == flag)).Pairwise
        (fun a b => a.drop (width-(i+1)) ≤ b.drop (width-(i+1))) := by
      have hF := hPrev.sublist (List.filter_sublist (p := fun w => maskSortBit i w == flag))
      refine hF.imp_of_mem ?_
      intro a b ha hb h
      obtain ⟨ha',haBit⟩ := List.mem_filter.mp ha
      obtain ⟨hb',hbBit⟩ := List.mem_filter.mp hb
      rw [beq_iff_eq] at haBit hbBit
      rw [maskSortDrop (by omega) (hWidth a ha'),maskSortDrop (by omega) (hWidth b hb'),haBit,hbBit]
      exact List.cons_le_cons _ h
    have hZero : (ys.filter (fun w => !maskSortBit i w)).Pairwise
        (fun a b => a.drop (width-(i+1)) ≤ b.drop (width-(i+1))) := by simpa using hPair false
    have hOne : (ys.filter (maskSortBit i)).Pairwise
        (fun a b => a.drop (width-(i+1)) ≤ b.drop (width-(i+1))) := by simpa using hPair true
    change (maskSortPass i ys).Pairwise _
    rw [maskSortPass,List.pairwise_append]
    refine ⟨hZero,hOne,?_⟩
    intro a ha b hb
    obtain ⟨ha',haBit⟩ := List.mem_filter.mp ha
    obtain ⟨hb',hbBit⟩ := List.mem_filter.mp hb
    have ha0 : maskSortBit i a = false := Bool.eq_false_of_not_eq_true' haBit
    rw [maskSortDrop (by omega) (hWidth a ha'),maskSortDrop (by omega) (hWidth b hb'),ha0,hbBit]
    exact (show false :: a.drop (width-i) < true :: b.drop (width-i) from List.Lex.rel (by decide)).le

theorem maskSort_eq_sort (width : ℕ) (xs : List Word) (hw : ∀ w ∈ xs, w.length = width) :
    maskSortSteps width xs = @Multiset.sort Word (↑xs : Multiset Word) (· ≤ ·)
      (fun _ _ => Classical.propDecidable _) inferInstance inferInstance inferInstance := by
  let sorted := @Multiset.sort Word (↑xs : Multiset Word) (· ≤ ·)
      (fun _ _ => Classical.propDecidable _) inferInstance inferInstance inferInstance
  have hs : sorted.Pairwise (· ≤ ·) :=
    @Multiset.pairwise_sort Word (↑xs : Multiset Word) (· ≤ ·)
      (fun _ _ => Classical.propDecidable _) inferInstance inferInstance inferInstance
  have hPerm : xs.Perm sorted := Multiset.coe_eq_coe.mp ((@Multiset.sort_eq Word (↑xs : Multiset Word) (· ≤ ·)
    (fun _ _ => Classical.propDecidable _) inferInstance inferInstance inferInstance).symm)
  apply List.Perm.eq_of_pairwise' _ hs ((maskSortSteps_perm width xs).trans hPerm)
  simpa only [Nat.sub_self,List.drop_zero] using maskSortSteps_pairwise (width := width) le_rfl xs hw

end BoundedWeights
