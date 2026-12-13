module

public import Solution.Frontier.AttachmentCuts
public import Solution.Optimization.RootedPurchase
public import Solution.Graph.BidirectedIndex
import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Round the vertex-deletion cut capacities through a directed network.
The two orientations of each physical label pay for at most two copies
of its fractional capacity. Tree steps in the network cost zero. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 650000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph}

@[expose] def deleteCut (G : Graph) (A : Edges G) (v : V G) (S : Shore G) : Edges G :=
  G.cut (G.internal A (univ.erase v)) S

lemma mem_deleteCut_iff {A : Edges G} {v : V G} {S : Shore G} {e : E G} :
    e ∈ deleteCut G A v S ↔ e ∈ A ∧ (G.ends e).1 ≠ v ∧ (G.ends e).2 ≠ v ∧
      ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S) := by
  simp [deleteCut,cut,internal,and_assoc]

lemma deleteCut_mono {A B : Edges G} (h : A ⊆ B) (v : V G) (S : Shore G) :
    deleteCut G A v S ⊆ deleteCut G B v S := fun _ he =>
  mem_deleteCut_iff.mpr ⟨h (mem_deleteCut_iff.mp he).1,(mem_deleteCut_iff.mp he).2⟩

@[expose] def entryOrientation (G : Graph) (S : Shore G) (e : E G) : Arc G :=
  (e,decide ((G.ends e).1 ∈ S))

lemma entryOrientation_spec {A : Edges G} {v : V G} {S : Shore G} {e : E G}
    (he : e ∈ deleteCut G A v S) :
    let a := G.arcEnds (entryOrientation G S e)
    a.1 ≠ v ∧ a.2 ≠ v ∧ a.1 ∉ S ∧ a.2 ∈ S := by
  obtain ⟨_,h₁,h₂,hcut⟩ := mem_deleteCut_iff.mp he
  by_cases h : (G.ends e).1 ∈ S
  · simp only [entryOrientation,arcEnds,decide_eq_true h,Bool.true_eq,ite_true,Prod.fst_swap,Prod.snd_swap]
    exact ⟨h₂,h₁,fun h' => hcut (iff_of_true h h'),h⟩
  · simp only [entryOrientation,arcEnds,decide_eq_false h,Bool.false_eq_true,ite_false]
    exact ⟨h₁,h₂,h,not_not.mp (fun h' => hcut (iff_of_false h h'))⟩

lemma orientation_deleteCut {v : V G} {S : Shore G} {a : Arc G} {A : Edges G} (ha : a.1 ∈ A)
    (h₁ : (G.arcEnds a).1 ≠ v) (h₂ : (G.arcEnds a).2 ≠ v)
    (hS : (G.arcEnds a).1 ∉ S) (hT : (G.arcEnds a).2 ∈ S) : a.1 ∈ deleteCut G A v S := by
  obtain ⟨e,b⟩ := a
  cases b
  · exact mem_deleteCut_iff.mpr ⟨ha,h₁,h₂,fun h => hS (h.mpr hT)⟩
  · exact mem_deleteCut_iff.mpr ⟨ha,h₂,h₁,fun h => hS (h.mp hT)⟩

abbrev AttachmentArc (G : Graph) := Arc G ⊕ (V G × V G)

@[expose] def attachmentIndex (G : Graph) : Fin ((G.m+G.m) + G.n*G.n) ≃ AttachmentArc G :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr G.bidirectedArc finProdFinEquiv.symm)

@[expose] def attachmentTail (T : RootOrder (V G)) : AttachmentArc G → V G
  | .inl a => T.attachment (G.arcEnds a).1 (G.arcEnds a).2
  | .inr a => a.1

@[expose] def attachmentHead : AttachmentArc G → V G
  | .inl a => (G.arcEnds a).2
  | .inr a => a.2

@[expose] def attachmentEnabled (T : RootOrder (V G)) (P : Shore G) : AttachmentArc G → Bool
  | .inl _ => true
  | .inr a => decide (T.freeStep P a.1 a.2)

@[expose] def attachmentPrice (w : Guide G) : AttachmentArc G → ℚ
  | .inl a => w a.1
  | .inr _ => 0

@[expose] def attachmentNetwork (T : RootOrder (V G)) (P : Shore G) (w : Guide G) : RootedPurchaseNetwork where
  n := G.n
  m := (G.m+G.m) + G.n*G.n
  tail := attachmentTail T ∘ attachmentIndex G
  head := attachmentHead ∘ attachmentIndex G
  root := T.root
  demand := 1
  enabled := attachmentEnabled T P ∘ attachmentIndex G
  price := attachmentPrice w ∘ attachmentIndex G

@[expose] def attachmentCapacity (T : RootOrder (V G)) (P : Shore G) (x : Guide G) : AttachmentArc G → ℚ
  | .inl a => x a.1
  | .inr a => if T.freeStep P a.1 a.2 then 1 else 0

lemma attachment_network_feasible (T : RootOrder (V G)) (P : Shore G) (w x : Guide G)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hcuts : ∀ v ∈ P, v ≠ T.root → ∀ S : Shore G, S.Nonempty → T.root ∉ S → v ∉ S →
      (1 : ℚ) ≤ ∑ e ∈ deleteCut G univ v S, x e) :
    (attachmentNetwork T P w).feasible (attachmentCapacity T P x ∘ attachmentIndex G) := by
  let N := attachmentNetwork T P w
  let f := attachmentCapacity T P x
  let ι := attachmentIndex G
  refine ⟨fun i => ?_,fun U hU hR => ?_⟩
  · change 0 ≤ f (ι i) ∧ f (ι i) ≤ (if attachmentEnabled T P (ι i) then 1 else 0)
    cases h : ι i with
    | inl a => simpa [f,h,attachmentCapacity,attachmentEnabled] using hx a.1
    | inr a => by_cases hp : T.freeStep P a.1 a.2 <;> simp [f,h,attachmentCapacity,attachmentEnabled,hp]
  · let contribution (a : AttachmentArc G) : ℚ :=
      if attachmentTail T a ∉ U ∧ attachmentHead a ∈ U then f a else 0
    have hsum : directedCutValue N.tail N.head (f ∘ ι) U = ∑ i, contribution (ι i) := by
      apply sum_congr rfl
      intro i _
      by_cases h : attachmentTail T (ι i) ∉ U ∧ attachmentHead (ι i) ∈ U
      · have hk : N.tail i ∉ U ∧ N.head i ∈ U := h
        rw [ite_eq_left hk]
        rw [show contribution (ι i) = f (ι i) from ite_eq_left h]
        rfl
      · have hk : ¬ (N.tail i ∉ U ∧ N.head i ∈ U) := h
        rw [ite_eq_right hk]
        simp only [contribution,ite_eq_right h]
    change (N.demand : ℚ) ≤ directedCutValue N.tail N.head (f ∘ ι) U
    rw [hsum,show N.demand = 1 from rfl,Int.cast_one]
    rw [Equiv.sum_comp ι contribution]
    have hnn (a : AttachmentArc G) : 0 ≤ contribution a := by
      cases a with
      | inl a => simp only [contribution,f,attachmentCapacity]; split <;> simp_all only [hx a.1 |>.1,le_refl]
      | inr a => dsimp [contribution,f,attachmentCapacity]; positivity
    by_cases h : T.stepClosed P U
    · obtain ⟨v,hv,hvr,S,hS,hSR,hSv,hEnter⟩ := T.closed_entry_test P U hU hR h
      apply (hcuts v hv hvr S hS hSR hSv).trans
      let a (e : E G) : AttachmentArc G := .inl (entryOrientation G S e)
      have hi : Function.Injective a := fun e e' he => congrArg Prod.fst (Sum.inl.inj he)
      have heq : ∑ e ∈ deleteCut G univ v S, x e =
          ∑ i ∈ (deleteCut G univ v S).image a, contribution i := by
        rw [sum_image hi.injOn]
        apply sum_congr rfl
        intro e he
        have hs := entryOrientation_spec he
        obtain ⟨hTail,hHead⟩ := hEnter _ _ hs.1 hs.2.2.1 hs.2.2.2
        change x e = (if T.attachment (G.arcEnds (entryOrientation G S e)).1
          (G.arcEnds (entryOrientation G S e)).2 ∉ U ∧ (G.arcEnds (entryOrientation G S e)).2 ∈ U then x e else 0)
        rw [ite_eq_left ⟨hTail,hHead⟩]
      rw [heq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hnn i)
    · simp only [RootOrder.stepClosed,not_forall,not_imp] at h
      obtain ⟨a,b,hab,hb,ha⟩ := h
      let i : AttachmentArc G := .inr (a,b)
      have hi : contribution i = 1 := by
        change (if a ∉ U ∧ b ∈ U then (if T.freeStep P a b then 1 else 0) else 0) = (1 : ℚ)
        rw [ite_eq_left ⟨ha,hb⟩,ite_eq_left hab]
      rw [← hi]
      exact single_le_sum (fun j _ => hnn j) (mem_univ i)

@[expose] def attachmentPurchased (p : Fin ((G.m+G.m) + G.n*G.n) → ℚ) : Edges G :=
  univ.filter fun e => ∃ b : Bool, 0 < p ((attachmentIndex G).symm (.inl (e,b)))

lemma attachment_spend (T : RootOrder (V G)) (P : Shore G) (w x : Guide G)
    (hw : ∀ e, 0 ≤ w e)
    (p : Fin ((G.m+G.m) + G.n*G.n) → ℚ) (hp : (attachmentNetwork T P w).feasible p)
    (hpBin : ∀ a, p a = 0 ∨ p a = 1)
    (hMin : (∑ a, (attachmentNetwork T P w).price a * p a) ≤
      ∑ a, (attachmentNetwork T P w).price a * (attachmentCapacity T P x ∘ attachmentIndex G) a) :
    G.cost w (attachmentPurchased p) ≤ 2*(∑ e, w e * x e) := by
  let ι := attachmentIndex G
  let q (j : AttachmentArc G) := p (ι.symm j)
  have heq (r : Fin ((G.m+G.m) + G.n*G.n) → ℚ) :
      (∑ a, (attachmentNetwork T P w).price a * r a) = ∑ a, attachmentPrice w a * r (ι.symm a) := by
    change (∑ a, attachmentPrice w (ι a) * r a) = _
    rw [← Equiv.sum_comp ι (fun a => attachmentPrice w a * r (ι.symm a))]
    simp
  rw [heq,heq] at hMin
  have hsum (r : AttachmentArc G → ℚ) :
      (∑ a, attachmentPrice w a * r a) =
        (∑ e, w e * r (.inl (e,false))) + (∑ e, w e * r (.inl (e,true))) := by
    rw [Fintype.sum_sum_type]
    simp only [attachmentPrice,zero_mul,sum_const_zero,add_zero,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib, add_comm]
  have hr (a : AttachmentArc G) : (attachmentCapacity T P x ∘ attachmentIndex G) (ι.symm a) =
      attachmentCapacity T P x a := by
    change attachmentCapacity T P x (ι (ι.symm a)) = _
    rw [ι.apply_symm_apply]
  simp only [hr,hsum,attachmentCapacity] at hMin
  calc
    G.cost w (attachmentPurchased p) ≤ (∑ e, w e * q (.inl (e,false))) + (∑ e, w e * q (.inl (e,true))) := by
      rw [cost,attachmentPurchased,sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro e _
      have h₀ := (hp.1 (ι.symm (.inl (e,false)))).1
      have h₁ := (hp.1 (ι.symm (.inl (e,true)))).1
      by_cases h : ∃ b : Bool, 0 < q (.inl (e,b))
      · rw [ite_eq_left h]
        obtain ⟨b,hb⟩ := h
        have he : q (.inl (e,b)) = 1 := (hpBin _).resolve_left hb.ne'
        cases b
        · rw [he,mul_one]
          exact le_add_of_nonneg_right (mul_nonneg (hw e) h₁)
        · rw [he,mul_one]
          exact le_add_of_nonneg_left (mul_nonneg (hw e) h₀)
      · rw [ite_eq_right h]
        exact add_nonneg (mul_nonneg (hw e) h₀) (mul_nonneg (hw e) h₁)
    _ ≤ _ := by
      rw [two_mul]
      exact hMin

lemma tree_cut_separated (A : Edges G) (hA : G.tree A) (r v : V G) (S : Shore G)
    (h : deleteCut G A v S = ∅) : (rootedOrder G A hA r).treeSeparated v S := by
  intro x hx hxv hpv
  have hrx : r ≠ x := Ne.symm hx
  let f := Classical.choose (G.rootEnds_child_exists hA r x hrx)
  obtain ⟨hf,hfx⟩ := Classical.choose_spec (G.rootEnds_child_exists hA r x hrx)
  have heq : (rootedOrder G A hA r).parent x = (G.rootEnds A r f).1 := by
    simp only [rootedOrder,dite_eq_left hrx,f]
  rw [heq] at hpv ⊢
  by_contra hn
  have he : f ∈ deleteCut G A v S := by
    have hs : (G.rootEnds A r f).2 ≠ v := fun h => hxv (hfx.symm.trans h)
    have hsep : ¬ ((G.rootEnds A r f).1 ∈ S ↔ (G.rootEnds A r f).2 ∈ S) := by rwa [hfx]
    by_cases hd : G.rootDepth A r (G.ends f).1 < G.rootDepth A r (G.ends f).2
    · simp only [rootEnds,ite_eq_left hd] at hpv hs hsep
      exact mem_deleteCut_iff.mpr ⟨hf,hpv,hs,hsep⟩
    · simp only [rootEnds,ite_eq_right hd] at hpv hs hsep
      exact mem_deleteCut_iff.mpr ⟨hf,hs,hpv,fun ha => hsep ha.symm⟩
  exact notMem_empty f (h ▸ he)

lemma attachment_repairs (A : Edges G) (hA : G.tree A) (r : V G) (P : Shore G) (w : Guide G)
    {p : Fin ((G.m+G.m) + G.n*G.n) → ℚ} (hp : (attachmentNetwork (rootedOrder G A hA r) P w).feasible p)
    (v : V G) (hv : v ∈ P) (hvr : v ≠ r) (S : Shore G) (hS : S.Nonempty) (hSR : r ∉ S) (hSv : v ∉ S) :
    (deleteCut G (A ∪ attachmentPurchased p) v S).Nonempty := by
  by_contra h
  have hEmpty := not_nonempty_iff_eq_empty.mp h
  have hAEmpty : deleteCut G A v S = ∅ :=
    subset_empty.mp (hEmpty ▸ deleteCut_mono subset_union_left v S)
  let T := rootedOrder G A hA r
  let ι := attachmentIndex G
  have hTree := tree_cut_separated A hA r v S hAEmpty
  have hClosed : T.stepClosed P S := T.deleted_cut_closed P hv hvr hSR hSv hTree
  have hCut := hp.2 S hS hSR
  change (1 : ℚ) ≤ directedCutValue (attachmentTail T ∘ ι) (attachmentHead ∘ ι) p S at hCut
  have hz : directedCutValue (attachmentTail T ∘ ι) (attachmentHead ∘ ι) p S = 0 := by
    unfold directedCutValue
    apply sum_eq_zero
    intro i _
    change (if attachmentTail T (ι i) ∉ S ∧ attachmentHead (ι i) ∈ S then p i else 0) = _
    split
    · rename_i hEnter
      cases hi : ι i with
      | inl a =>
        simp only [hi,attachmentTail,attachmentHead] at hEnter
        by_contra! hNot
        have hPos : 0 < p i := lt_of_le_of_ne (hp.1 i).1 hNot.symm
        have he : a.1 ∈ attachmentPurchased p := mem_filter.mpr ⟨mem_univ _,a.2,by
          change 0 < p (ι.symm (.inl (a.1,a.2)))
          have he : ι.symm (.inl a) = i := ι.symm_apply_eq.mpr hi.symm
          simpa only [Prod.eta,he] using hPos⟩
        have ht := T.deleted_cut_entry hSR hSv hTree hEnter.2 hEnter.1
        have hc := orientation_deleteCut (A := A ∪ attachmentPurchased p) (mem_union_right _ he)
          ht.2 (fun hc => hSv (hc ▸ hEnter.2)) ht.1 hEnter.2
        exact notMem_empty _ (hEmpty ▸ hc)
      | inr a =>
        simp only [hi,attachmentTail,attachmentHead] at hEnter
        have hf : ¬ T.freeStep P a.1 a.2 := fun h => hEnter.1 (hClosed _ _ h hEnter.2)
        have hle := (hp.1 i).2
        change p i ≤ (if attachmentEnabled T P (ι i) then 1 else 0) at hle
        simp only [hi,attachmentEnabled,decide_eq_false hf,Bool.false_eq_true,ite_false] at hle
        exact le_antisymm hle (hp.1 i).1
    · rfl
  rw [hz] at hCut
  exact (by norm_num : ¬ (1 : ℚ) ≤ 0) hCut

end WeightedECSS.Frontier
