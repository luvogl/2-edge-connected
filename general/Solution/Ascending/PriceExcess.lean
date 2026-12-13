module

public import Solution.Ascending.BandAccounting
public import Solution.Optimization.PriceIntegral
import Solution.Optimization.SpanningTree
import Mathlib.Tactic

/-! The fractional mass above a threshold exceeds the remaining tree rank.
Integrating that excess over the price intervals gives the MST deficit. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

@[expose] def priceExcess (d : Guide G) (x : Point G) (t : ℝ) : ℝ :=
  G.mass x (univ.filter fun e => t < (d e : ℝ)) -
    ((G.components (univ.filter fun e => (d e : ℝ) ≤ t)).card - 1 : ℕ)

theorem priceExcess_nonneg {d : Guide G} {x : Point G} (hx : G.boxed x) (t : ℝ) :
    0 ≤ G.priceExcess d x t :=
  sub_nonneg.mpr (G.mass_price_tail_ge_components hx (realPoint d) t)

theorem priceExcess_at_grid {d : Guide G} {p : Grid} {x : Point G} (hn : 0 < G.n) (i : ℕ) :
    G.priceExcess d x ((p.top i / qGrid : ℚ) : ℝ) = G.bandExcess d p x i := by
  have hP : (univ : Edges G).filter (fun e => ((p.top i / qGrid : ℚ) : ℝ) < (d e : ℝ)) = G.pending d p i := by
    ext e
    simp only [mem_filter,pending,Rat.cast_lt]
  have he : (univ : Edges G).filter (fun e => (d e : ℝ) ≤ ((p.top i / qGrid : ℚ) : ℝ)) =
      univ \ G.pending d p i := by
    ext e
    simp only [mem_filter,mem_univ,true_and,pending,mem_sdiff,not_lt,Rat.cast_le]
  have hc : 1 ≤ (G.oldParts d p i).card := card_pos.mpr ⟨G.component (univ \ G.pending d p i) ⟨0,hn⟩,
    (G.mem_components_iff _ _).mpr ⟨⟨0,hn⟩,rfl⟩⟩
  unfold priceExcess bandExcess
  rw [hP,he]
  change _ - (((G.oldParts d p i).card - 1 : ℕ) : ℝ) = _
  rw [Nat.cast_sub hc,Nat.cast_one]
  ring

theorem sum_priceExcess_eq {d : Guide G} {x : Point G} (hx : G.boxed x) (hn : 0 < G.n)
    (hd : ∀ e, 0 ≤ d e) (P : Finset ℝ) (hP : ∀ w ∈ P, 0 ≤ w)
    (hcover : ∀ e, (d e : ℝ) ∈ P) :
    (∑ w ∈ P, (w - PriceIntegral.previous P 0 w) * G.priceExcess d x (PriceIntegral.previous P 0 w)) =
      G.dot d x - G.mst d := by
  obtain ⟨T,_,hT,hmin,htail⟩ := G.exists_minimum_price_tree univ (realPoint d)
    (fun e => by change (0 : ℝ) ≤ d e; exact_mod_cast hd e) hn (G.joined_univ_of_boxed hx)
  have hcost (T : Edges G) : G.mass (realPoint d) T = (G.cost d T : ℝ) := by
    simp only [mass,realPoint,cost,Rat.cast_sum]
  have hmst : G.mst d = G.mass (realPoint d) T := by
    unfold mst
    apply le_antisymm
    · apply csInf_le
      · exact ⟨G.mass (realPoint d) T,fun z hz => by
          obtain ⟨S,hS,rfl⟩ := hz
          rw [← hcost]
          exact hmin S (subset_univ _) hS⟩
      · exact ⟨T,hT,hcost T⟩
    · have hne : {v | ∃ T, G.tree T ∧ v = (G.cost d T : ℝ)}.Nonempty := ⟨_,T,hT,hcost T⟩
      apply le_csInf hne
      intro z hz
      obtain ⟨S,hS,rfl⟩ := hz
      rw [← hcost]
      exact hmin S (subset_univ _) hS
  have hdot : G.dot d x = ∑ w ∈ P, (w - PriceIntegral.previous P 0 w) *
      G.mass x (univ.filter fun e => PriceIntegral.previous P 0 w < (d e : ℝ)) :=
    PriceIntegral.sum_price_mul univ (realPoint d) x P hP (fun e _ => hcover e)
  rw [hmst,hdot,G.mass_priceIntegral (realPoint d) T P hP (fun e _ => hcover e),← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [← mul_sub,htail]
  rfl

end WeightedECSS.Graph
