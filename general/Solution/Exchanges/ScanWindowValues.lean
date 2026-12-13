module

public import Solution.Exchanges.ScanBadEnds
public import Solution.Exchanges.ScanOrder
public import Solution.Exchanges.ScanPredecessor
import Mathlib.Tactic

/-! Express a price interval length as a rational sum over distinct input prices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def Graph.windowLabels (G : Graph) (lo hi : ℚ) : Edges G :=
  univ.filter (fun e => lo < G.c e ∧ G.c e < hi ∧ G.firstAtPrice e)

theorem Graph.price_injective_on_first (G : Graph) {lo hi : ℚ} :
    Set.InjOn (fun e : E G => (G.c e : ℝ)) (G.windowLabels lo hi : Set (E G)) := by
  intro e he f hf h
  change (G.c e : ℝ) = (G.c f : ℝ) at h
  have hc : G.c e = G.c f := by exact_mod_cast h
  have he' := (mem_filter.mp he).2.2.2
  have hf' := (mem_filter.mp hf).2.2.2
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact hf' e h hc
  · exact he' f h hc.symm

private theorem Graph.exists_firstAtPrice (G : Graph) (e : E G) :
    ∃ f : E G, G.firstAtPrice f ∧ G.c f = G.c e := by
  let labels : Edges G := univ.filter (fun f => G.c f = G.c e)
  have he : e ∈ labels := by simp [labels]
  let f := labels.min' ⟨e,he⟩
  have hf : f ∈ labels := min'_mem _ _
  have hp := (mem_filter.mp hf).2
  exact ⟨f,fun k hk heq => hk.not_ge (min'_le labels k (mem_filter.mpr ⟨mem_univ _,heq.trans hp⟩)),hp⟩

private theorem Graph.windowPrices_eq (G : Graph) (lo hi : ℚ) :
    (G.windowLabels lo hi).image (fun e => (G.c e : ℝ)) =
      G.priceSteps.filter (fun w => (lo : ℝ) < w ∧ w < (hi : ℝ)) := by
  ext w
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hh,_⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ e),by exact_mod_cast hl,by exact_mod_cast hh⟩
  · intro h
    obtain ⟨hw,hl,hh⟩ := mem_filter.mp h
    obtain ⟨e,_,rfl⟩ := mem_image.mp hw
    obtain ⟨f,hf,he⟩ := G.exists_firstAtPrice e
    have hl' : lo < G.c f := by rw [he]; exact_mod_cast hl
    have hh' : G.c f < hi := by rw [he]; exact_mod_cast hh
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hl',hh',hf⟩,by exact_mod_cast he⟩

structure ScanWindow where
  G : Graph
  D : Arcs G
  w : Mix (Arcs G)
  e : E G
  lo : ℚ
  hi : ℚ
  γ : ℚ

namespace ScanWindow

@[expose] def fields (a : ScanWindow) : List Word :=
  [graphWord a.G,a.G.arcsWord a.D,List.replicate a.e.val true,ratWord a.lo,ratWord a.hi,ratWord a.γ]

@[expose] def rows (a : ScanWindow) : Word := wordBatch (a.w.map (moveItem a.G))

@[expose] def word (a : ScanWindow) : Word := frameFields a.fields a.rows

@[expose] def pred (a : ScanWindow) (p : ℚ) : ℚ := a.G.rationalPredecessor a.lo p

@[expose] def bad (a : ScanWindow) (v : ℝ) : Prop := a.G.badEndpoints a.D a.w (a.γ : ℝ) a.e v

@[expose] def interval (a : ScanWindow) (p : ℚ) : ℚ :=
  if a.bad (a.pred p : ℝ) then p-a.pred p else 0

@[expose] def term (a : ScanWindow) (e : E a.G) : ℚ :=
  if e ∈ a.G.windowLabels a.lo a.hi then a.interval (a.G.c e) else 0

@[expose] def length (a : ScanWindow) : ℚ :=
  (∑ e, a.term e) + (if a.lo < a.hi then a.interval a.hi else 0)

private theorem interval_cast (a : ScanWindow) (p : ℚ) :
    (a.interval p : ℝ) = if a.bad (a.G.prevPrice (a.lo : ℝ) (p : ℝ))
      then (p : ℝ)-a.G.prevPrice (a.lo : ℝ) (p : ℝ) else 0 := by
  have he : (a.pred p : ℝ) = a.G.prevPrice (a.lo : ℝ) (p : ℝ) := a.G.rationalPredecessor_cast a.lo p
  unfold interval
  rw [← he]
  split <;> simp only [Rat.cast_sub,Rat.cast_zero]

theorem length_cast (a : ScanWindow) :
    (a.length : ℝ) = a.G.priceLength (a.lo : ℝ) (a.hi : ℝ) a.bad := by
  let W := a.G.priceSteps.filter (fun t => (a.lo : ℝ) < t ∧ t < (a.hi : ℝ))
  let value := fun t : ℝ => if a.bad (a.G.prevPrice (a.lo : ℝ) t) then t-a.G.prevPrice (a.lo : ℝ) t else 0
  have hSum : ((∑ e, a.term e : ℚ) : ℝ) = ∑ t ∈ W, value t := by
    rw [show W = _ from (a.G.windowPrices_eq a.lo a.hi).symm,
      Finset.sum_image (fun _ hx _ hy he => a.G.price_injective_on_first hx hy he),
      Rat.cast_sum]
    rw [Graph.windowLabels,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    have he : e ∈ a.G.windowLabels a.lo a.hi ↔ a.lo < a.G.c e ∧ a.G.c e < a.hi ∧ a.G.firstAtPrice e := by
      simp only [Graph.windowLabels,mem_filter,mem_univ,true_and]
    by_cases h : e ∈ a.G.windowLabels a.lo a.hi
    · simpa only [term,h,he.mp h,true_and,ite_true,value] using a.interval_cast (a.G.c e)
    · simp only [term,h,he.not.mp h,ite_false,Rat.cast_zero]
  unfold length Graph.priceLength
  rw [Rat.cast_add,hSum]
  by_cases h : a.lo < a.hi
  · have hlt : (a.lo : ℝ) < a.hi := by exact_mod_cast h
    have hh : (a.hi : ℝ) ∉ W := by simp [W]
    have hSet : ((insert (a.hi : ℝ) a.G.priceSteps).filter (fun t => (a.lo : ℝ) < t ∧ t ≤ (a.hi : ℝ))) =
        insert (a.hi : ℝ) W := by
      ext t
      simp only [W,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl | hp,hl,ht⟩
        · exact Or.inl rfl
        · exact ht.eq_or_lt.imp_right (fun hs => ⟨hp,hl,hs⟩)
      · rintro (rfl | ⟨hw,hl,hu⟩)
        · exact ⟨Or.inl rfl,hlt,le_rfl⟩
        · exact ⟨Or.inr hw,hl,hu.le⟩
    rw [ite_eq_left h,a.interval_cast,hSet,Finset.sum_insert hh]
    exact add_comm _ _
  · have hle : (a.hi : ℝ) ≤ a.lo := by exact_mod_cast le_of_not_gt h
    have he : W = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact ((mem_filter.mp ht).2.1.trans ((mem_filter.mp ht).2.2.trans_le hle)).false
    have he' : ((insert (a.hi : ℝ) a.G.priceSteps).filter (fun t => (a.lo : ℝ) < t ∧ t ≤ (a.hi : ℝ))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact ((mem_filter.mp ht).2.1.trans_le ((mem_filter.mp ht).2.2.trans hle)).false
    rw [he,he',ite_eq_right h]
    simp

end ScanWindow
end WeightedECSS
