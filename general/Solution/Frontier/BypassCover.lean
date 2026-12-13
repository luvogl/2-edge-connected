module

public import Model
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic

/-! Choose a bypass for the first uncovered demand and retain it over its
consecutive interval. Every comparison label is charged at most once. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

variable {ι E : Type} [DecidableEq E]
variable (rank : ι → ℕ) (works : E → ι → Prop)

structure BypassCover (works : E → ι → Prop) (B : Finset E) (demands : List ι) where
  blocks : List (E × List ι)
  covers : blocks.flatMap Prod.snd = demands
  nonempty : ∀ b ∈ blocks, b.2 ≠ []
  labels : ∀ b ∈ blocks, b.1 ∈ B
  applies : ∀ b ∈ blocks, ∀ i ∈ b.2, works b.1 i
  distinct : (blocks.map Prod.fst).Nodup

private lemma split_prefix (e : E) (tail : List ι) :
    ∃ (front rest : List ι), front ++ rest = tail ∧ (∀ i ∈ front, works e i) ∧
      (rest = [] ∨ ∃ j r, rest = j::r ∧ ¬ works e j) := by
  induction tail with
  | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
  | cons j l ih =>
    by_cases h : works e j
    · obtain ⟨front,rest,he,hFront,hR⟩ := ih
      exact ⟨j::front,rest,by simp only [List.cons_append,he],fun i hi =>
        (List.mem_cons.mp hi).elim (fun hh => hh.symm ▸ h) (hFront i),hR⟩
    · exact ⟨[],j::l,rfl,by simp,Or.inr ⟨j,l,rfl,h⟩⟩

theorem choose_bypass_cover (B : Finset E) (demands : List ι)
    (sorted : demands.Pairwise (fun i j => rank i < rank j))
    (valid : ∀ i ∈ demands, ∃ e ∈ B, works e i)
    (consecutive : ∀ e {i j k}, i ∈ demands → j ∈ demands → k ∈ demands →
      rank i < rank j → rank j < rank k → works e i → works e k → works e j) :
    Nonempty (BypassCover works B demands) := by
  induction B using Finset.strongInductionOn generalizing demands
  rename_i B ih
  cases demands with
  | nil => exact ⟨⟨[],rfl,by simp,by simp,by simp,by simp⟩⟩
  | cons i tail =>
    obtain ⟨e,he,hei⟩ := valid i List.mem_cons_self
    obtain ⟨front,rest,hRest,hFront,hFirst⟩ := split_prefix works e tail
    have hAll : (i::front) ++ rest = i::tail := by simp only [List.cons_append,hRest]
    have hs : rest.Pairwise (fun i j => rank i < rank j) := by
      rw [← hAll,List.pairwise_append] at sorted
      exact sorted.2.1
    have unused (j : ι) (hj : j ∈ rest) : ¬ works e j := by
      rcases hFirst with hEmpty | ⟨k,s,hHead,hNot⟩
      · exact (List.not_mem_nil (hEmpty ▸ hj)).elim
      · have hs' : k::s = rest := hHead.symm
        rw [hHead] at hj hs
        rcases List.mem_cons.mp hj with heq | hm
        · exact heq.symm ▸ hNot
        · intro h
          have hkTail : k ∈ tail := by
            rw [← hRest]
            exact List.mem_append_right _ (hs' ▸ List.mem_cons_self)
          have h₁ := (List.pairwise_cons.mp sorted).1 k hkTail
          have h₂ := (List.pairwise_cons.mp hs).1 _ hm
          exact hNot (consecutive e List.mem_cons_self (List.mem_cons_of_mem _ hkTail)
        (hAll ▸ List.mem_append_right (i::front) (hHead.symm ▸ List.mem_cons_of_mem _ hm)) h₁ h₂ hei h)
    have hValid (j : ι) (hj : j ∈ rest) : ∃ f ∈ B.erase e, works f j := by
      obtain ⟨f,hf,hW⟩ := valid j (hAll ▸ List.mem_append_right (i::front) hj)
      exact ⟨f,mem_erase.mpr ⟨fun h => unused j hj (h ▸ hW),hf⟩,hW⟩
    have hCons e {i' j k} (hi' : i' ∈ rest) (hj : j ∈ rest) (hk : k ∈ rest) :=
      consecutive e (hAll ▸ List.mem_append_right (i::front) hi')
        (hAll ▸ List.mem_append_right (i::front) hj) (hAll ▸ List.mem_append_right (i::front) hk)
    obtain ⟨R⟩ := ih (B.erase e) (erase_ssubset he) rest hs hValid @hCons
    refine ⟨⟨(e,i::front)::R.blocks,?_,?_,?_,?_,?_⟩⟩
    · simpa only [List.flatMap_cons,Prod.snd,R.covers] using hAll
    · intro b hb
      exact (List.mem_cons.mp hb).elim (fun h => by simp [h]) (R.nonempty b)
    · intro b hb
      exact (List.mem_cons.mp hb).elim (fun h => h.symm ▸ he) (fun h => (mem_erase.mp (R.labels b h)).2)
    · intro b hb j hj
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (List.mem_cons.mp hj).elim (fun h => h.symm ▸ hei) (hFront j)
      · exact R.applies b hb j hj
    · simp only [List.map_cons,Prod.fst,List.nodup_cons,R.distinct,and_true]
      intro h
      obtain ⟨b,hb,hEq⟩ := List.mem_map.mp h
      exact (mem_erase.mp (R.labels b hb)).1 hEq

theorem BypassCover.cost {works : E → ι → Prop} {B : Finset E} {demands : List ι}
    (P : BypassCover works B demands) (price : E → ℚ) (hPrice : ∀ e, 0 ≤ price e) :
    (P.blocks.map (price ∘ Prod.fst)).sum ≤ ∑ e ∈ B,price e := by
  let labels := P.blocks.map Prod.fst
  have h : (labels.map price).sum = ∑ e ∈ labels.toFinset,price e := by
    rw [List.sum_toFinset _ P.distinct]
  rw [← List.map_map,h]
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hPrice e)
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact P.labels b hb

end WeightedECSS.Frontier
