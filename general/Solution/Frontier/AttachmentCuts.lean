module

public import Solution.Frontier.RootOrder
import Mathlib.Tactic

/-! Reduce connectivity after a vertex deletion to ordinary directed root cuts.
An oriented physical link enters at its actual head and leaves the first
branch on the source side of the common ancestor. If the source is the
common ancestor, its tail is in the first branch on the target side. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.RootOrder

variable {α : Type} [Fintype α] [DecidableEq α] (T : RootOrder α)

@[expose] def attachment (s t : α) : α :=
  if T.meet s t = s then T.branch s t else T.branch (T.meet s t) s

@[expose] def freeStep (P : Finset α) (a b : α) : Prop :=
  T.before b a ∨ (a = T.parent b ∧ b ≠ T.root ∧ (a = T.root ∨ a ∉ P))

@[expose] def stepClosed (P U : Finset α) : Prop :=
  ∀ a b, T.freeStep P a b → b ∈ U → a ∈ U

@[expose] def branchShore (v : α) (U : Finset α) : Finset α :=
  univ.filter fun w => v ≠ w ∧ T.before v w ∧ T.branch v w ∈ U

lemma branch_stable {v x y : α} (hvx : T.before v x) (hne : v ≠ x) (hxy : T.before x y) :
    T.branch v y = T.branch v x := by
  obtain ⟨hb,hbx,hp,hd⟩ := T.branch_spec hvx hne
  have hn : T.branch v x ≠ T.root := by
    intro h
    have hl := T.depth_mono (T.initial v)
    rw [h] at hd
    omega
  exact T.branch_eq_of_parent hn hp (T.trans hbx hxy)

lemma separates_branches {v s t : α} (hvs : T.before v s) (hvt : T.before v t)
    (hbr : T.branch v s ≠ T.branch v t) : T.meet s t = v := by
  by_contra hne
  have hv := (T.meet_of s t v).mpr ⟨hvs,hvt⟩
  have hs := T.branch_stable hv (Ne.symm hne) (T.meet_left s t)
  have ht := T.branch_stable hv (Ne.symm hne) (T.meet_right s t)
  exact hbr (hs.trans ht.symm)

lemma entry_tail_shallow {v s t : α} (hvt : T.before v t) (hvs : ¬ T.before v s) :
    T.depth (T.attachment s t) ≤ T.depth v := by
  let a := T.meet s t
  have hav : T.before a v := (T.chain (T.meet_right s t) hvt).resolve_right
    (fun h => hvs (T.trans h (T.meet_left s t)))
  have hn : a ≠ v := fun h => hvs (h ▸ T.meet_left s t)
  have hd := T.strict hav hn
  change T.depth a < T.depth v at hd
  unfold attachment
  by_cases ha : T.meet s t = s
  · have hst : s ≠ t := fun h => hvs (h.symm ▸ hvt)
    rw [ite_eq_left ha]
    have hb : T.depth (T.branch s t) = T.depth s + 1 :=
      (T.branch_spec (ha ▸ T.meet_right s t) hst).2.2.2
    have hda : T.depth a = T.depth s := congrArg T.depth ha
    omega
  · rw [ite_eq_right ha]
    have hb := (T.branch_spec (T.meet_left s t) ha).2.2.2
    change T.depth (T.branch a s) = T.depth a + 1 at hb
    change T.depth (T.branch a s) ≤ T.depth v
    omega

lemma closed_entry_test (P U : Finset α) (hne : U.Nonempty) (hr : T.root ∉ U) (hc : T.stepClosed P U) :
    ∃ v ∈ P, v ≠ T.root ∧ ∃ S : Finset α, S.Nonempty ∧ T.root ∉ S ∧ v ∉ S ∧
      ∀ s t, s ≠ v → s ∉ S → t ∈ S → T.attachment s t ∉ U ∧ t ∈ U := by
  obtain ⟨b,hb,hMin⟩ := exists_min_image U T.depth hne
  have hbr : b ≠ T.root := fun h => hr (h ▸ hb)
  let v := T.parent b
  obtain ⟨hvb,hd⟩ := T.parent_of hbr
  have hvb' : v ≠ b := fun h => by
    change T.depth v + 1 = T.depth b at hd
    rw [h] at hd
    omega
  have hv : v ∉ U := fun h => by have hle := hMin v h; change T.depth v + 1 = T.depth b at hd; omega
  have hp : ¬ (v = T.root ∨ v ∉ P) :=
    fun h => hv (hc _ _ (Or.inr ⟨rfl,hbr,h⟩) hb)
  have hvr : v ≠ T.root := fun h => hp (Or.inl h)
  let S := T.branchShore v U
  have hS (x : α) : x ∈ S ↔ v ≠ x ∧ T.before v x ∧ T.branch v x ∈ U := by simp [S,branchShore]
  refine ⟨v,not_not.mp (fun h => hp (Or.inr h)),hvr,S,⟨b,(hS b).mpr ⟨hvb',hvb,?_⟩⟩,?_,?_,?_⟩
  · rwa [T.branch_eq_of_parent hbr rfl (T.refl b)]
  · intro h
    exact hvr (T.antisymm ((hS _).mp h).2.1 (T.initial v))
  · exact fun h => ((hS _).mp h).1 rfl
  · intro s t hsv hs ht
    obtain ⟨hvt',hvt,hU⟩ := (hS t).mp ht
    have hBt := (T.branch_spec hvt hvt').2.1
    refine ⟨?_,hc _ _ (Or.inl hBt) hU⟩
    by_cases hvs : T.before v s
    · have hBs : T.branch v s ∉ U := fun h => hs ((hS s).mpr ⟨Ne.symm hsv,hvs,h⟩)
      have he := T.separates_branches hvs hvt (fun h => hBs (h.symm ▸ hU))
      simp only [attachment,he,ite_eq_right (Ne.symm hsv)]
      exact hBs
    · intro h
      have hh := T.entry_tail_shallow hvt hvs
      have hle := hMin _ h
      change T.depth v + 1 = T.depth b at hd
      omega

@[expose] def treeSeparated (v : α) (S : Finset α) : Prop :=
  ∀ x, x ≠ T.root → x ≠ v → T.parent x ≠ v → (T.parent x ∈ S ↔ x ∈ S)

private lemma side_const {v a b : α} {S : Finset α} (he : T.treeSeparated v S)
    (hab : T.before a b) (hva : ¬ T.before a v) : a ∈ S ↔ b ∈ S := by
  have aux (k : ℕ) : ∀ x, T.depth x = k → T.before a x → (a ∈ S ↔ x ∈ S) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hdepth hab
      by_cases hab' : a = b
      · simp [hab']
      · have hbr : b ≠ T.root := fun h => hab' (T.antisymm (h ▸ hab) (h ▸ T.initial a))
        have hp := T.parent_between hab hab'
        have hn : b ≠ v := fun h => hva (h ▸ hab)
        have hpn : T.parent b ≠ v := fun h => hva (h ▸ hp)
        have hd := (T.parent_of hbr).2
        exact (ih (T.depth (T.parent b)) (by omega) _ rfl hp).trans (he b hbr hn hpn)
  exact aux _ b rfl hab

private lemma side_below {v x : α} {S : Finset α} (he : T.treeSeparated v S)
    (hr : T.root ∉ S) (hx : x ∈ S) : T.before v x := by
  have aux (k : ℕ) : ∀ w, T.depth w = k → w ∈ S → T.before v w := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hdepth hx
      by_contra hV
      have hxr : x ≠ T.root := fun h => hr (h ▸ hx)
      obtain ⟨hpx,hd⟩ := T.parent_of hxr
      have hxv : x ≠ v := fun h => hV (h ▸ T.refl v)
      have hpv : T.parent x ≠ v := fun h => hV (h ▸ hpx)
      exact hV (T.trans (ih (T.depth (T.parent x)) (by omega) _ rfl ((he x hxr hxv hpv).mpr hx)) hpx)
  exact aux _ x rfl hx

lemma deleted_cut_closed (P : Finset α) {v : α} {S : Finset α} (hv : v ∈ P) (hvr : v ≠ T.root)
    (hr : T.root ∉ S) (hS : v ∉ S) (hTree : T.treeSeparated v S) : T.stepClosed P S := by
  intro a b h hb
  rcases h with hab | ⟨ha,hbr,hp⟩
  · have hvb := T.side_below hTree hr hb
    have hne : ¬ T.before b v := fun h => hS ((T.antisymm hvb h) ▸ hb)
    exact (T.side_const hTree hab hne).mp hb
  · have hn : T.parent b ≠ v := by
      intro h
      have ha' := ha.trans h
      exact hp.elim (fun h => hvr (ha'.symm.trans h)) (fun h => h (ha'.symm ▸ hv))
    have hbv : b ≠ v := fun h => hS (h ▸ hb)
    exact ha.symm ▸ (hTree b hbr hbv hn).mpr hb

lemma deleted_cut_entry {v s t : α} {S : Finset α} (hr : T.root ∉ S) (hV : v ∉ S)
    (hTree : T.treeSeparated v S) (ht : t ∈ S) (hTail : T.attachment s t ∉ S) : s ∉ S ∧ s ≠ v := by
  have hvt := T.side_below hTree hr ht
  have htne : v ≠ t := fun h => hV (h.symm ▸ ht)
  have sideBranch {a x : α} (ha : T.before v a) (hne : a ≠ x) (hax : T.before a x) (hx : x ∈ S) :
      T.branch a x ∈ S := by
    obtain ⟨hab,hbx,_,hd⟩ := T.branch_spec hax hne
    have hVa := T.depth_mono ha
    have hNb : ¬ T.before (T.branch a x) v := by
      intro h
      have hle := T.depth_mono h
      omega
    exact (T.side_const hTree hbx hNb).mpr hx
  refine ⟨?_,?_⟩
  · intro hs
    have hvs := T.side_below hTree hr hs
    let a := T.meet s t
    have hva : T.before v a := (T.meet_of s t v).mpr ⟨hvs,hvt⟩
    by_cases h : T.meet s t = s
    · by_cases he : s = t
      · have hb : T.branch s t = t := by
          rw [he,branch,dite_eq_right]
          rintro ⟨x,hx⟩
          exact (mem_filter.mp hx).2.1 (T.antisymm (mem_filter.mp hx).2.2.1 (mem_filter.mp hx).2.2.2)
        exact hTail (by simpa only [attachment,ite_eq_left h,hb] using ht)
      · exact hTail (by simpa only [attachment,ite_eq_left h] using sideBranch hvs he (h ▸ T.meet_right s t) ht)
    · exact hTail (by simpa only [attachment,ite_eq_right h] using sideBranch hva h (T.meet_left s t) hs)
  · intro he
    subst s
    have ha : T.meet v t = v := T.antisymm (T.meet_left v t) ((T.meet_of v t v).mpr ⟨T.refl v,hvt⟩)
    exact hTail (by simpa only [attachment,ite_eq_left ha] using sideBranch (T.refl v) htne hvt ht)

end WeightedECSS.Frontier.RootOrder
