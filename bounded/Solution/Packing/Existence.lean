module

public import Model
import Solution.Flow.CutDecomposition
import Solution.Flow.RootedPair
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Packing.ArcExpectations

/-! Decompose rational arc capacities and extract a rooted pair from each integral point. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private def guideCapacity (g : Guide G) (e : E G) : ℚ := by
  classical
  exact if e ∈ G.free then 1 else g e

private lemma guideCapacity_link (g : Guide G) {e : E G} (he : e ∈ G.links) :
    guideCapacity G g e = g e := by
  simp [guideCapacity,(mem_sdiff.mp he).2]

private lemma guideCapacity_cut (g : Guide G) (hx : G.cutFeasible (realPoint g))
    (S : Shore G) (hS : G.proper S) : (2:ℚ) ≤ ∑ e ∈ G.cut univ S, guideCapacity G g e := by
  classical
  have h := (cutFeasible_iff_capacity G _).mp hx |>.2 S hS
  have hsplit : G.free ∪ G.links = (univ : Edges G) := by ext e; simp [links]
  have hdisj : Disjoint (G.cut G.free S) (G.cut G.links S) := by
    apply disjoint_left.mpr
    intro e hf hl
    exact (mem_sdiff.mp ((mem_cut_iff G _ _ _).mp hl).1).2 ((mem_cut_iff G _ _ _).mp hf).1
  rw [← hsplit, cut_union, sum_union hdisj]
  have hfree : (∑ e ∈ G.cut G.free S, guideCapacity G g e) = (G.cut G.free S).card := by
    have he : ∀ e ∈ G.cut G.free S, guideCapacity G g e = 1 := fun e he => by
      simp [guideCapacity,((mem_cut_iff G _ _ _).mp he).1]
    rw [sum_congr rfl he]
    simp
  have hlink : (∑ e ∈ G.cut G.links S, guideCapacity G g e) = ∑ e ∈ G.cut G.links S, g e :=
    sum_congr rfl fun _ he => guideCapacity_link G g ((mem_cut_iff G _ _ _).mp he).1
  rw [hfree,hlink]
  simp only [realPoint] at h
  exact_mod_cast h

private lemma guideCapacity_box (g : Guide G) (hx : G.cutFeasible (realPoint g)) (e : E G) :
    0 ≤ guideCapacity G g e ∧ guideCapacity G g e ≤ 1 := by
  classical
  by_cases h : e ∈ G.free
  · simp [guideCapacity,h]
  · rw [guideCapacity_link G g (mem_sdiff.mpr ⟨mem_univ e,h⟩)]
    have hbox := cut_box G hx (mem_sdiff.mpr ⟨mem_univ e,h⟩)
    simp only [realPoint] at hbox
    exact_mod_cast hbox

private lemma rooted_pair_of_binary_point (r : V G) (u : Arc G → ℚ) (hu : ∀ a, u a = 0 ∨ u a = 1)
    (hc : ∀ S : Shore G, S.Nonempty → r ∉ S →
      (2:ℚ) ≤ directedCutValue (fun a => (G.arcEnds a).1) (fun a => (G.arcEnds a).2) u S) :
    ∃ D : Pair G, G.packedPair r D ∧ ∀ a ∈ D.1 ∪ D.2, u a = 1 := by
  classical
  let T : Arcs G := univ.filter fun a => u a = 1
  have hfit : u = fun a => if a ∈ T then 1 else 0 := by
    funext a
    rcases hu a with h | h <;> simp [T,h]
  have hcut (S : Shore G) (hs : S.Nonempty) (hr : r ∉ S) : 2 ≤ (enteringArcs G T S).card := by
    have h := hc S hs hr
    rw [hfit, directedCutValue_incidence G T S] at h
    exact_mod_cast h
  obtain ⟨A,B,hA,hB,hAB,hsub⟩ := pack_two_rooted_arborescences G r T hcut
  exact ⟨(A,B),⟨hA,hB,hAB⟩,fun a ha => (mem_filter.mp (hsub ha)).2⟩

/-- Rational cut capacities dominate the arc marginals of a mixture of rooted pairs. -/
theorem exists_arborescence_packing (g : Guide G) (r : V G) (hx : G.cutFeasible (realPoint g)) :
    ∃ w, G.packing (realPoint g) r w ∧ mean w G.arcPrice ≤ 2*G.z (realPoint g) ∧ w.length ≤ 2*G.m+1 := by
  classical
  let q (a : Arc G) := guideCapacity G g a.1
  let tail (a : Arc G) := (G.arcEnds a).1
  let head (a : Arc G) := (G.arcEnds a).2
  have hq (S : Shore G) (hS : S.Nonempty) (hr : r ∉ S) :
      (2:ℚ) ≤ directedCutValue tail head q S := by
    have h := guideCapacity_cut G g hx S ⟨hS,fun he => hr (he.symm ▸ mem_univ r)⟩
    rw [← directedCutValue_of_edge_caps G (guideCapacity G g) S] at h
    exact h
  obtain ⟨v,hlen,hv,hvs,hm⟩ := exists_rooted_cut_mixture tail head r 2 q (fun a => guideCapacity_box G g hx a.1) hq
  let ok (u : Arc G → ℚ) (D : Pair G) := G.packedPair r D ∧ ∀ a ∈ D.1 ∪ D.2, u a = 1
  let pick (u : Arc G → ℚ) : Pair G := if h : ∃ D, ok u D then h.choose else (∅,∅)
  have hp (a : (Arc G → ℚ) × ℚ) (ha : a ∈ v) : ok a.1 (pick a.1) := by
    have hs : ∃ D, ok a.1 D :=
      rooted_pair_of_binary_point G r a.1 (hvs a ha).1 (hvs a ha).2
    simpa only [pick, dite_eq_left hs] using hs.choose_spec
  let w : Mix (Pair G) := v.map fun a => (pick a.1,a.2)
  have hd : distribution w := by
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact hv.1 b hb
    · simpa only [w,List.map_map,Function.comp_def] using hv.2
  have hpack : G.packing (realPoint g) r w := by
    refine ⟨hd,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (hp b hb).1
    · intro a
      have hCast : ((q a : ℚ) : ℝ) = if a.1 ∈ G.free then 1 else realPoint g a.1 := by
        by_cases ha : a.1 ∈ G.free <;> simp [q,guideCapacity,realPoint,ha]
      have hBound (b : (Arc G → ℚ) × ℚ) (hb : b ∈ v) :
          (if a ∈ (pick b.1).1 ∪ (pick b.1).2 then (1:ℝ) else 0) ≤ b.1 a := by
        by_cases ha : a ∈ (pick b.1).1 ∪ (pick b.1).2
        · simp [ha,(hp b hb).2 a ha]
        · rcases (hvs b hb).1 a with h | h <;> simp [ha,h]
      have hs : ((v.map fun b => b.2 * b.1 a).sum : ℚ) = q a := hm a
      have hsum_cast (u : Mix (Arc G → ℚ)) :
          (((u.map fun b => b.2 * b.1 a).sum : ℚ) : ℝ) =
            (u.map fun b => (b.2:ℝ) * (b.1 a:ℝ)).sum := by
        induction u with
        | nil => simp
        | cons b bs ih => simp [ih]
      rw [← hCast, ← hs, hsum_cast]
      unfold mean
      simp only [w, List.map_map,Function.comp_def]
      exact List.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (hBound b hb) (by exact_mod_cast hv.1 b hb)
  refine ⟨w,hpack,mean_arcPrice_le G hpack,?_⟩
  simpa only [w,List.length_map,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm G.m 2] using hlen

end BoundedWeights
