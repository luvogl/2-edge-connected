module

public import Model
import Solution.Graph.Connectivity
import Solution.Paths.LayerForestStructure
import Solution.Paths.LayerStates
import Solution.Paths.Ports
import Solution.Paths.Unbiased

/-! Choose a layer with few incoming arcs and extend the remaining paths to a maximal forest. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private def rotatedRank {l : ℕ} (c j : Fin l) : ℕ :=
  if c.val ≤ j.val then j.val-c.val else l+j.val-c.val

private lemma rotatedRank_advance {l : ℕ} {c i j : Fin l} (hj : j = nextLayer i) (hn : j ≠ c) :
    rotatedRank c i < rotatedRank c j := by
  have hne : j.val ≠ c.val := fun h => hn (Fin.ext h)
  have hi := i.isLt
  have hc := c.isLt
  have hjv := congrArg Fin.val hj
  rw [nextLayer_val] at hjv
  unfold rotatedRank
  split at hjv <;> split <;> split <;> omega

lemma exists_sparse_cycle_trim {l : ℕ} (hl : 3 ≤ l) {s : G.levelState l} {x : Point G}
    (hP : G.paths G.free) {M : Arcs G} (hM : G.matching s x M) :
    ∃ A, G.trimmed M A ∧ G.pathOutcome (G.free ∪ A) ∧
      (M.card : ℝ) ≤ (A.card : ℝ) + G.k/(l:ℝ) := by
  classical
  let level (a : Arc G) := (s (G.comp (G.arcEnds a).2)).1
  let bank (j : Fin l) := M.filter (fun a => level a = j)
  have hfin : (univ : Finset (Fin l)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨c,_,hmin⟩ := exists_min_image (univ : Finset (Fin l)) (fun j => (bank j).card) hfin
  have hcard : (∑ j : Fin l, (bank j).card) = M.card :=
    (card_eq_sum_card_fiberwise (f := level) (fun _ _ => mem_univ _)).symm
  have hleast : l*(bank c).card ≤ M.card := calc
    _ = ∑ _ : Fin l, (bank c).card := by simp
    _ ≤ ∑ j : Fin l, (bank j).card := sum_le_sum fun j _ => hmin j (mem_univ _)
    _ = _ := hcard
  have hMsize : M.card ≤ G.k := by
    have hinj : (↑M : Set (Arc G)).InjOn (fun a => G.comp (G.arcEnds a).1) := by
      intro a ha b hb he
      by_contra hn
      exact (hM.2 a ha b hb hn).1 he
    have h := card_le_card_of_injOn (fun a => G.comp (G.arcEnds a).1)
      (show (↑M : Set (Arc G)).MapsTo _ (↑(univ : Finset (FreeComponent G)) : Set (FreeComponent G)) from
        fun _ _ => mem_univ _) hinj
    simpa [FreeComponent,k] using h
  have hbound : ((bank c).card : ℝ) ≤ G.k/(l:ℝ) := by
    apply (le_div_iff₀ (show (0:ℝ) < l by exact_mod_cast (show 0 < l by omega))).mpr
    rw [mul_comm]
    exact_mod_cast hleast.trans hMsize
  let D := M \ bank c
  have hrank (a : Arc G) (ha : a ∈ D) :
      rotatedRank c (s (G.comp (G.arcEnds a).1)).1 < rotatedRank c (s (G.comp (G.arcEnds a).2)).1 := by
    obtain ⟨haM,haC⟩ := mem_sdiff.mp ha
    exact rotatedRank_advance (advance_of_y_pos G s x a (hM.1 a haM))
      (fun h => haC (mem_filter.mpr ⟨haM,h⟩))
  obtain ⟨A,hA,hAp,hSize⟩ := exists_trimmed_matching G hl hP hM (show D ⊆ M from sdiff_subset)
    (fun C => rotatedRank c (s C).1) hrank
  have hsplit : D.card + (bank c).card = M.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have heq : (D.card : ℝ) + (bank c).card = M.card := by exact_mod_cast hsplit
  have hle : (D.card : ℝ) ≤ A.card := by exact_mod_cast hSize
  exact ⟨A,hA,hAp,by linarith⟩

end BoundedWeights
