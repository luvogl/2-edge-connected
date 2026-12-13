module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Connected subtrees overlapping in at most one vertex can each charge
all but one of their marked vertices to a common forest budget. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

universe u v
variable {V : Type u} [DecidableEq V] {K : Type v} [DecidableEq K]

private theorem forest_leaf_in (F : SimpleGraph V) (hF : F.IsAcyclic) {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ a ∈ W, ∀ b ∈ W, F.Adj v a → F.Adj v b → a = b := by
  classical
  let H := F.induce (↑W : Set V)
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : Nonempty W := hW.to_subtype
  have hedge := (hF.induce (↑W : Set V)).ncard_edgeSet_add_one_le_card
  change H.edgeSet.ncard + 1 ≤ Nat.card ↥W at hedge
  have heq : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [heq,Nat.card_eq_fintype_card,Fintype.card_coe] at hedge
  have hex : ∃ v : W, H.degree v ≤ 1 := by
    by_contra! h
    have hl : 2 * W.card ≤ ∑ v : W, H.degree v := calc
      _ = ∑ _v : W, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => h v
    have hs := H.sum_degrees_eq_twice_card_edges
    simp only [← SimpleGraph.ncard_neighborSet] at hl hs
    have hc : 2 * W.card ≤ 2 * H.edgeFinset.card := hl.trans (le_of_eq hs)
    have hlt : H.edgeFinset.card + 1 ≤ W.card := hedge
    omega
  obtain ⟨v,hv⟩ := hex
  refine ⟨v.val,v.property,?_⟩
  intro a ha b hb ha' hb'
  have hna : (⟨a,ha⟩ : W) ∈ H.neighborFinset v := (H.mem_neighborFinset v _).mpr ha'
  have hnb : (⟨b,hb⟩ : W) ∈ H.neighborFinset v := (H.mem_neighborFinset v _).mpr hb'
  by_contra hn
  have hpair := card_le_card (insert_subset hna (singleton_subset_iff.mpr hnb))
  have hn' : (⟨a,ha⟩ : W) ≠ ⟨b,hb⟩ := fun h => hn (congrArg Subtype.val h)
  rw [card_pair hn',H.card_neighborFinset_eq_degree] at hpair
  omega

omit [DecidableEq V] in
private theorem path_avoids_forest_leaf {F : SimpleGraph V} {W : Finset V} {v a b : V}
    (hleaf : ∀ w ∈ W, ∀ z ∈ W, F.Adj v w → F.Adj v z → w = z)
    (ha : a ≠ v) (hb : b ≠ v) {p : F.Walk a b} (hp : p.IsPath)
    (hW : ∀ w ∈ p.support, w ∈ W) : v ∉ p.support := by
  intro h
  obtain ⟨l,r,_,_,hp'⟩ := hp.mem_support_iff_exists_append.mp h
  have hl := l.not_nil_of_ne ha
  have hr := r.not_nil_of_ne hb.symm
  have hlmem := List.mem_of_mem_dropLast (l.penultimate_mem_dropLast_support hl)
  have hrmem := List.mem_of_mem_tail (r.snd_mem_tail_support hr)
  have hleft := l.adj_penultimate hl
  have hright := r.adj_snd hr
  have heq := hleaf l.penultimate (hW _ (hp'.symm ▸ l.support_subset_support_append_left r hlmem))
    r.snd (hW _ (hp'.symm ▸ l.support_subset_support_append_right r hrmem)) hleft.symm hright
  exact ((hp' ▸ hp).ne_of_mem_support_of_append hright.ne.symm hlmem hrmem) heq

theorem sum_subtree_marked_card_sub_one_le (F : SimpleGraph V) (hF : F.IsAcyclic) (A : Finset K)
    (W U : Finset V) (B : K → Finset V) (hU : U ⊆ W) (hB : ∀ i ∈ A, B i ⊆ W)
    (hpath : ∀ i ∈ A, ∀ a ∈ B i, ∀ b ∈ B i, ∃ p : F.Walk a b, p.IsPath ∧ ∀ w ∈ p.support, w ∈ B i)
    (hinter : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (∑ i ∈ A, ((B i ∩ U).card - 1)) ≤ U.card := by
  induction W using Finset.strongInductionOn generalizing U B
  rename_i W ih
  rcases W.eq_empty_or_nonempty with hW | hW
  · have hU' : U = ∅ := subset_empty.mp (hW ▸ hU)
    simp [hU']
  obtain ⟨v,hv,hleaf⟩ := forest_leaf_in F hF hW
  let B' (i : K) := (B i).erase v
  let U' := U.erase v
  have hsmall := ih (W.erase v) (erase_ssubset hv) U' B' (erase_subset_erase v hU)
    (fun i hi => erase_subset_erase v (hB i hi)) (by
      intro i hi a ha b hb
      obtain ⟨p,hp,hQ⟩ := hpath i hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      have hno := path_avoids_forest_leaf hleaf (mem_erase.mp ha).1 (mem_erase.mp hb).1 hp
        (fun w hw => hB i hi (hQ w hw))
      exact ⟨p,hp,fun w hw => mem_erase.mpr ⟨fun h => hno (h ▸ hw),hQ w hw⟩⟩) (by
      intro i hi j hj hne
      exact (card_le_card (inter_subset_inter (erase_subset _ _) (erase_subset _ _))).trans
        (hinter i hi j hj hne))
  let charges (i : K) : Prop := v ∈ B i ∩ U ∧ ((B i ∩ U).erase v).Nonempty
  have hcharge_unique {i j : K} (hi : i ∈ A) (hj : j ∈ A) (hci : charges i) (hcj : charges j) : i = j := by
    by_contra hne
    have hw (k : K) (hk : k ∈ A) (hc : charges k) : ∃ w ∈ B k, F.Adj v w := by
      obtain ⟨z,hz⟩ := hc.2
      obtain ⟨p,_,hp⟩ := hpath k hk v (mem_inter.mp hc.1).1 z (mem_inter.mp (mem_of_mem_erase hz)).1
      have ha := p.adj_snd (p.not_nil_of_ne (mem_erase.mp hz).1.symm)
      exact ⟨p.snd,hp _ (p.getVert_mem_support 1),ha⟩
    obtain ⟨a,ha,ha'⟩ := hw i hi hci
    obtain ⟨b,hb,hb'⟩ := hw j hj hcj
    have heq := hleaf a (hB i hi ha) b (hB j hj hb) ha' hb'
    have hn := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hci.1).1,(mem_inter.mp hcj.1).1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha,heq.symm ▸ hb⟩)))
    rw [card_pair ha'.ne] at hn
    have hbnd := hinter i hi j hj hne
    omega
  have hcount (i : K) : ((B i ∩ U).card - 1) = ((B' i ∩ U').card - 1) + (if charges i then 1 else 0) := by
    have hset : B' i ∩ U' = (B i ∩ U).erase v := by ext w; simp [B',U']; tauto
    rw [hset]
    unfold charges
    by_cases h : v ∈ B i ∩ U
    · have hc := card_erase_add_one h
      by_cases he : ((B i ∩ U).erase v).Nonempty
      · have hp := card_pos.mpr he
        simp only [h,he,and_self,ite_true]
        omega
      · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
        simp only [h,he,and_false,ite_false]
        omega
    · simp [h,erase_eq_of_notMem]
  calc
    _ = (∑ i ∈ A, ((B' i ∩ U').card - 1)) + ∑ i ∈ A, (if charges i then 1 else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => hcount i
    _ ≤ U.card := by
      by_cases h : ∃ i ∈ A, charges i
      · obtain ⟨i,hi,hci⟩ := h
        have hs (j : K) (hj : j ∈ A) : (if charges j then (1 : ℕ) else 0) = if j = i then 1 else 0 := by
          by_cases h : j = i
          · subst j; simp [hci]
          · have hn : ¬ charges j := fun hc => h (hcharge_unique hj hi hc hci)
            simp [h,hn]
        rw [sum_congr rfl hs, sum_ite_eq', ite_eq_left hi]
        exact (Nat.add_le_add_right hsmall _).trans (le_of_eq (card_erase_add_one (mem_inter.mp hci.1).2))
      · have hs (i : K) (hi : i ∈ A) : (if charges i then (1 : ℕ) else 0) = 0 :=
            ite_eq_right (fun hc => h ⟨i,hi,hc⟩)
        rw [sum_congr rfl hs]
        simpa using hsmall.trans (card_le_card (erase_subset v U))

end WeightedECSS
