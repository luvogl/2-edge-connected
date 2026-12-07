module

public import Solution.Surplus.JoinExchange
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity

/-! Contract a zero-cost edge and lift a parity join by deciding whether to restore its label. -/

public section
noncomputable section
open Finset
open scoped symmDiff
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def mergeEndpoint (e : E G) (v : V G) : V G :=
  if v = (G.ends e).2 then (G.ends e).1 else v

abbrev mergeEnds (e : E G) : Graph :=
  {G with ends := fun f => (G.mergeEndpoint e (G.ends f).1,G.mergeEndpoint e (G.ends f).2)}

@[expose] def mergeShore (e : E G) (S : Shore G) : Shore G :=
  univ.filter fun v => G.mergeEndpoint e v ∈ S

lemma cut_mergeEnds (e : E G) (A : Edges G) (S : Shore G) :
    (G.mergeEnds e).cut A S = G.cut A (G.mergeShore e S) := by
  classical
  ext f
  simp only [mem_cut_iff,mergeShore,mem_filter,mem_univ,true_and]

private lemma mergeEndpoint_eq (e : E G) : G.mergeEndpoint e (G.ends e).1 = G.mergeEndpoint e (G.ends e).2 := by
  simp [mergeEndpoint]

lemma cut_mergeEnds_erase (e : E G) (A : Edges G) (S : Shore G) :
    (G.mergeEnds e).cut (A.erase e) S = G.cut A (G.mergeShore e S) := by
  classical
  have he : e ∉ (G.mergeEnds e).cut A S := by
    rw [mem_cut_iff]
    simp [mergeEndpoint_eq G e]
  rw [cut_erase,erase_eq_of_notMem he,cut_mergeEnds]

private lemma mergeShore_singleton_of_ne (e : E G) {u : V G}
    (h₁ : u ≠ (G.ends e).1) (h₂ : u ≠ (G.ends e).2) :
    G.mergeShore e {u} = {u} := by
  classical
  ext v
  by_cases h : v = (G.ends e).2
  · simp [mergeShore,mergeEndpoint,h,Ne.symm h₁,Ne.symm h₂]
  · simp [mergeShore,mergeEndpoint,h]

lemma lift_merge_join {A J D : Edges G} (e : E G) (he : e ∈ A)
    (c : E G → ℕ) (hc : c e = 0) (hD : D ⊆ A.erase e)
    (h : (G.mergeEnds e).odd D = (G.mergeEnds e).odd (J.erase e)) :
    ∃ L ⊆ A, G.odd L = G.odd J ∧ G.joinWeight c L = (G.mergeEnds e).joinWeight c D := by
  classical
  let W := G.odd (D ∆ J)
  have hW : W ⊆ ({(G.ends e).1,(G.ends e).2} : Shore G) := by
    intro v hv
    by_contra hn
    have h₁ : v ≠ (G.ends e).1 := fun he => hn (mem_insert.mpr (Or.inl he))
    have h₂ : v ≠ (G.ends e).2 := fun he => hn (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))
    have hp := equal_odd_vertices_cut_parity (G.mergeEnds e) h {v}
    have heD : e ∉ D := fun h => notMem_erase e A (hD h)
    have heq : D.erase e = D := erase_eq_of_notMem heD
    rw [← heq,cut_mergeEnds_erase,cut_mergeEnds_erase,mergeShore_singleton_of_ne G e h₁ h₂] at hp
    have hh (B : Edges G) : (G.cut B {v}).card = G.degree B v := rfl
    rw [hh,hh,Nat.ModEq] at hp
    have hiff : v ∈ G.odd D ↔ v ∈ G.odd J := by
      simp only [mem_odd_iff,Nat.odd_iff,hp]
    change v ∈ G.odd (D ∆ J) at hv
    rw [odd_symmDiff G,mem_symmDiff] at hv
    tauto
  have hWcard := card_le_card hW
  have hPair : ({(G.ends e).1,(G.ends e).2} : Shore G).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hEven := Nat.even_iff.mp (even_card_odd G (D ∆ J))
  by_cases hempty : W = ∅
  · have heq : G.odd D = G.odd J := by
      change G.odd (D ∆ J) = ∅ at hempty
      rwa [odd_symmDiff G,symmDiff_eq_empty] at hempty
    exact ⟨D,hD.trans (erase_subset _ _),heq,rfl⟩
  · have hnon := card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
    have htwo : W.card = 2 := by
      change W.card % 2 = 0 at hEven
      omega
    have hSet := eq_of_subset_of_card_le hW (hPair.trans htwo.ge)
    have hne : (G.ends e).1 ≠ (G.ends e).2 := by
      intro heq
      have hh := congrArg card hSet
      simp [heq,htwo] at hh
    have heD : e ∉ D := fun h => notMem_erase e A (hD h)
    have hins : insert e D = D ∆ ({e} : Edges G) := by
      rw [symmDiff_comm,Finset.symmDiff_eq_union (disjoint_singleton_left.mpr heD),singleton_union]
    have hOddL : G.odd (insert e D) = G.odd J := by
      rw [hins,odd_symmDiff G,odd_singleton G e hne,← hSet]
      change G.odd D ∆ G.odd (D ∆ J) = _
      rw [odd_symmDiff G,← symmDiff_assoc,symmDiff_self,bot_symmDiff]
    refine ⟨insert e D,insert_subset he (hD.trans (erase_subset _ _)),hOddL,?_⟩
    rw [joinWeight,sum_insert heD,hc,zero_add]
    rfl

end BoundedWeights.Graph
