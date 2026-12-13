module

public import Solution.Graph.RobustConnectivity
public import Solution.Graph.Connectivity
import Mathlib.Tactic

/-! Deleting a protected link preserves every covered cut of the relevant
kind, either on the physical paths or in their contracted quotient. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def quotientProtected (P Y : Edges G) (e : E G) : Prop :=
  ∀ S, e ∈ G.cut univ S → G.cut P S = ∅ → 2 ≤ (G.cut Y S).card

theorem quotientProtected_mono {P Y Y' : Edges G} (h : Y ⊆ Y') {e : E G}
    (he : G.quotientProtected P Y e) : G.quotientProtected P Y' e :=
  fun S hf hp => (he S hf hp).trans (card_le_card (G.cut_mono h S))

theorem cut_card_of_protected {A : Edges G} {e : E G} (h : G.protectedLabel A e)
    {S : Shore G} (he : e ∈ G.cut univ S) : 2 ≤ (G.cut A S).card := by
  have hsep := ((G.mem_cut_iff _ _ _).mp he).2
  by_cases hL : (G.ends e).1 ∈ S
  · exact h S ⟨hL,fun hR => hsep (iff_of_true hL hR)⟩
  · have hR : (G.ends e).2 ∈ S := by by_contra hn; exact hsep (iff_of_false hL hn)
    exact (G.robust_symm h) S ⟨hR,hL⟩

theorem quotient_of_protected {P Y : Edges G} {e : E G} (h : G.protectedLabel (P ∪ Y) e) :
    G.quotientProtected P Y e := by
  intro S he hp
  have hc := G.cut_card_of_protected h he
  rwa [G.cut_union,hp,empty_union] at hc

theorem quotientProtected_iff_deletions {P Y : Edges G} (hPY : Disjoint P Y) (e : E G) :
    G.quotientProtected P Y e ↔ G.joined (P ∪ Y) (G.ends e).1 (G.ends e).2 ∧
      ∀ f ∈ Y, G.joined ((P ∪ Y).erase f) (G.ends e).1 (G.ends e).2 := by
  have hd (f : E G) (hf : f ∈ Y) : (P ∪ Y).erase f = P ∪ Y.erase f := by
    have hno : f ∉ P := fun h => disjoint_left.mp hPY h hf
    ext x
    simp only [mem_union,mem_erase]
    by_cases h : x = f
    · subst x
      simp [hno]
    · simp [h]
  constructor
  · intro h
    have hsep (S : Shore G) (hs : G.separates S (G.ends e).1 (G.ends e).2) : e ∈ G.cut univ S :=
      (G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun h => hs.2 (h.mp hs.1)⟩
    refine ⟨fun S hs => ?_,fun f hf S hs => ?_⟩
    · rw [G.cut_union]
      by_cases hp : G.cut P S = ∅
      · rw [hp,empty_union]
        exact card_pos.mp (by have := h S (hsep S hs) hp; omega)
      · exact (nonempty_iff_ne_empty.mpr hp).mono subset_union_left
    · rw [hd f hf,G.cut_union]
      by_cases hp : G.cut P S = ∅
      · rw [hp,empty_union,G.cut_erase]
        have hcard := h S (hsep S hs) hp
        exact card_pos.mp (by
          by_cases hmem : f ∈ G.cut Y S
          · rw [card_erase_of_mem hmem]
            omega
          · rw [erase_eq_of_notMem hmem]
            omega)
      · exact (nonempty_iff_ne_empty.mpr hp).mono subset_union_left
  · rintro ⟨hjoin,herase⟩ S he hp
    have hs := ((G.mem_cut_iff _ _ _).mp he).2
    have hcuts : G.cut (P ∪ Y) S = G.cut Y S := by rw [G.cut_union,hp,empty_union]
    have hnonempty : ∀ B : Edges G, G.joined B (G.ends e).1 (G.ends e).2 → (G.cut B S).Nonempty := by
      intro B hB
      by_contra! hzero
      exact hs ((G.joined_iff _ _ _).mp hB S hzero)
    have hn := card_pos.mpr (hcuts ▸ hnonempty _ hjoin)
    by_contra! hc
    obtain ⟨f,hf⟩ := card_eq_one.mp (by omega : (G.cut Y S).card = 1)
    have hfY := ((G.mem_cut_iff _ _ _).mp (hf ▸ mem_singleton_self f)).1
    have hf' := hnonempty _ (herase f hfY)
    rw [G.cut_erase,hcuts,hf] at hf'
    simp at hf'

theorem prune_quotient_cut_preserved {P Y : Edges G} {e : E G}
    (h : G.quotientProtected P (Y.erase e) e) {S : Shore G} (hp : G.cut P S = ∅)
    (hy : 2 ≤ (G.cut Y S).card) : 2 ≤ (G.cut (Y.erase e) S).card := by
  by_cases hcross : e ∈ G.cut univ S
  · exact h S hcross hp
  · have hn : e ∉ G.cut Y S := fun he => hcross (G.cut_mono (subset_univ _) S he)
    rwa [G.cut_erase,erase_eq_of_notMem hn]

theorem prune_physical_cut_preserved {P Y : Edges G} {e : E G} (he : e ∉ P)
    (h : G.protectedLabel (P ∪ Y.erase e) e) {S : Shore G} (hy : 2 ≤ (G.cut (P ∪ Y) S).card) :
    2 ≤ (G.cut (P ∪ Y.erase e) S).card := by
  by_cases hcross : e ∈ G.cut univ S
  · exact G.cut_card_of_protected h hcross
  · have hA : P ∪ Y.erase e = (P ∪ Y).erase e := by
      ext f
      simp only [mem_union,mem_erase]
      by_cases h : f = e
      · subst f
        simp [he]
      · simp [h]
    rw [hA,G.cut_erase,erase_eq_of_notMem (fun he => hcross (G.cut_mono (subset_univ _) S he))]
    exact hy

end WeightedECSS.Graph
