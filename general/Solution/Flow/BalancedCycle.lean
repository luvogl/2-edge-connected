module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! A nonempty finite balanced directed multigraph contains a cycle whose
incoming and outgoing degrees are at most one. Edges keep their labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

theorem exists_balanced_cycle {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (E₀ : Finset E) (hne : E₀.Nonempty)
    (hbal : ∀ v, (E₀.filter (tail · = v)).card = (E₀.filter (head · = v)).card) :
    ∃ C ⊆ E₀, C.Nonempty ∧ ∀ v,
      (C.filter (tail · = v)).card = (C.filter (head · = v)).card ∧
        (C.filter (tail · = v)).card ≤ 1 := by
  classical
  let V₀ : Finset V := E₀.image tail
  have hv : V₀.Nonempty := hne.image _
  have hent (e : E) (he : e ∈ E₀) : head e ∈ V₀ := by
    have hc : 0 < (E₀.filter (head · = head e)).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    rw [← hbal (head e)] at hc
    obtain ⟨f,hf⟩ := card_pos.mp hc
    exact mem_image.mpr ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  let pick (v : V) : E :=
    if h : v ∈ V₀ then Classical.choose (mem_image.mp h) else hne.choose
  have hp (v : V) (h : v ∈ V₀) : pick v ∈ E₀ ∧ tail (pick v) = v := by
    simpa [pick,h] using Classical.choose_spec (mem_image.mp h)
  let next (v : V) : V := head (pick v)
  have hn : V₀.image next ⊆ V₀ := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact hent _ (hp v hv).1
  let stable := V₀.powerset.filter fun S => S.Nonempty ∧ S.image next ⊆ S
  have hs : stable.Nonempty := ⟨V₀,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hv,hn⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image stable Finset.card hs
  obtain ⟨hSV,hSne,hstep⟩ : S ⊆ V₀ ∧ S.Nonempty ∧ S.image next ⊆ S :=
    ⟨mem_powerset.mp (mem_filter.mp hS).1,(mem_filter.mp hS).2⟩
  have himage : S.image next = S := by
    apply eq_of_subset_of_card_le hstep
    exact hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr (hstep.trans hSV),hSne.image _,image_subset_image hstep⟩)
  have hinj : Set.InjOn next (↑S : Set V) :=
    card_image_iff.mp (congrArg Finset.card himage)
  let C := S.image pick
  have hC : C ⊆ E₀ := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (hp v (hSV hv)).1
  refine ⟨C,hC,hSne.image _,fun v => ?_⟩
  by_cases hv : v ∈ S
  · have htail : C.filter (tail · = v) = {pick v} := by
      ext e
      simp only [C,mem_filter,mem_image,mem_singleton]
      constructor
      · rintro ⟨⟨w,hw,rfl⟩,he⟩
        rw [(hp w (hSV hw)).2] at he
        rw [he]
      · rintro rfl
        exact ⟨⟨v,hv,rfl⟩,(hp v (hSV hv)).2⟩
    obtain ⟨w,hw,hwv⟩ := mem_image.mp (himage.symm ▸ hv)
    have hhead : C.filter (head · = v) = {pick w} := by
      ext e
      simp only [C,mem_filter,mem_image,mem_singleton]
      constructor
      · rintro ⟨⟨u,hu,rfl⟩,he⟩
        have heq : u = w := hinj hu hw (he.trans hwv.symm)
        rw [heq]
      · rintro rfl
        exact ⟨⟨w,hw,rfl⟩,hwv⟩
    simp [htail,hhead]
  · have htail : C.filter (tail · = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hem,he⟩ := mem_filter.mp he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hem
      exact hv ((he.symm.trans (hp w (hSV hw)).2) ▸ hw)
    have hhead : C.filter (head · = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hem,he⟩ := mem_filter.mp he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hem
      exact hv (hstep (mem_image.mpr ⟨w,hw,he⟩))
    simp [htail,hhead]

end WeightedECSS
