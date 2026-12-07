module

public import Solution.Graph.Parity
import Solution.Graph.Connectivity
import Solution.Graph.ParityPaths
import Solution.Graph.RobustConnectivity

/-! Extract paths or closed edge sets from the odd-vertex certificate. -/

public section
noncomputable section
open Finset
open scoped symmDiff
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma joined_of_two_odd {A : Edges G} {u v : V G} (huv : u ≠ v)
    (hOdd : G.odd A = ({u} : Shore G) ∆ {v}) : G.joined A u v := by
  classical
  intro S hS
  by_contra hn
  have he : G.cut A S = ∅ := not_nonempty_iff_eq_empty.mp hn
  have hset : S ∩ G.odd A = {u} := by
    have hu : u ∈ S := hS.1
    have hv : v ∉ S := hS.2
    ext w
    rw [hOdd]
    simp only [mem_inter,mem_symmDiff,mem_singleton]
    by_cases h : w = u
    · simp [h,hu,huv]
    · have hn : ¬ (w ∈ S ∧ w = v) := fun ⟨hw,he⟩ => hv (he ▸ hw)
      simpa [h] using hn
  have h := cut_odd_iff G A S
  rw [he,hset,card_empty,card_singleton] at h
  norm_num at h

/-- A nonbridge label belongs to an even edge set of maximum degree two. -/
lemma exists_even_piece_of_nonbridge {A : Edges G} {e : E G} (he : e ∈ A)
    (hj : G.joined (A.erase e) (G.ends e).1 (G.ends e).2) :
    ∃ C ⊆ A, e ∈ C ∧ G.odd C = ∅ ∧ ∀ v, G.degree C v ≤ 2 := by
  classical
  let u := (G.ends e).1
  let v := (G.ends e).2
  obtain ⟨P,hP,hdeg,hPar,hEmpty⟩ := exists_parity_path G hj
  have heP : e ∉ P := fun h => notMem_erase _ _ (hP h)
  have heq : insert e P = ({e} : Edges G) ∆ P := by
    rw [Finset.symmDiff_eq_union (disjoint_singleton_left.mpr heP),singleton_union]
  have hpar : G.odd (insert e P) = ∅ := by
    rw [heq,odd_symmDiff G,odd_singleton_xor G,hPar,symmDiff_self]
    rfl
  refine ⟨insert e P,insert_subset he (hP.trans (erase_subset _ _)),mem_insert_self _ _,hpar,?_⟩
  intro w
  by_cases hcross : ¬ (u ∈ ({w} : Shore G) ↔ v ∈ ({w} : Shore G))
  · have hone : G.degree P w ≤ 1 := by
      have hw : w ∈ G.odd P := by
        rw [hPar]
        simp only [mem_symmDiff,mem_singleton]
        simp only [mem_singleton] at hcross
        tauto
      have hp := Nat.odd_iff.mp ((mem_odd_iff G P w).mp hw)
      have := hdeg w
      omega
    change (G.cut (insert e P) {w}).card ≤ 2
    rw [cut_insert,ite_eq_left hcross,card_insert_of_notMem (fun h => heP ((mem_cut_iff G _ _ _).mp h).1)]
    change G.degree P w + 1 ≤ 2
    omega
  · change (G.cut (insert e P) {w}).card ≤ 2
    rw [cut_insert,ite_eq_right hcross]
    exact hdeg w

/-- An edge of an even subgraph belongs to a smaller even subgraph of maximum degree two. -/
lemma exists_even_piece_of_mem {A : Edges G} (hOdd : G.odd A = ∅) {e : E G} (he : e ∈ A) :
    ∃ C ⊆ A, e ∈ C ∧ G.odd C = ∅ ∧ ∀ v, G.degree C v ≤ 2 := by
  apply exists_even_piece_of_nonbridge G he
  by_contra hn
  obtain ⟨S,_,hS⟩ := bridge_cut G (show G.bridge A e from ⟨he,hn⟩)
  have h := cut_odd_iff G A S
  rw [hS,hOdd,inter_empty,card_empty,card_singleton] at h
  norm_num at h

end BoundedWeights.Graph
