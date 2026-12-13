module

public import Solution.Packing.OutputEncoding
import Solution.Exchanges.IntegratedComparison
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Mathlib.Tactic

/-! Decompose the rational capacities, then extract the union of a rooted
tree pair from each integral support. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

noncomputable def Machine.arcPacking : Machine :=
  Machine.preparePacking.compose
    ((Machine.keepFrameContext.pairOutput
      (Machine.takeFramePayload.compose Machine.cutMixture)).compose Machine.renderPacking)

theorem Machine.runs_arcPacking (G : Graph) (g : Guide G) (r : V G) (hg : G.ordinary (realPoint g)) :
    ∃ w, Machine.arcPacking.runs (graphWord G ++ guideWord g ++ natWord r.val) (mixWord G.arcsWord w) ∧
      G.dominated (realPoint g) r w ∧ mean w G.arcPrice ≤ 2*G.z (realPoint g) := by
  let N := G.packingNetwork r
  let p := G.packingCapacities g
  have he (a : Fin N.m) : N.enabled a = true := by simp [N,Graph.packingNetwork,Graph.bidirectedPurchase]
  have hc (a : Fin N.m) : N.price a = 0 := by simp [N,Graph.packingNetwork,Graph.bidirectedPurchase]
  have hp := (N.feasible_unit_iff he p).mp (G.packingCapacities_feasible r g hg)
  obtain ⟨xs,_,hxs,hsolve⟩ := Machine.runs_cutMixture N he hc rfl p hp
  let good (y : Fin N.m → ℚ) (P : Pair G) : Prop :=
    G.packedPair r P ∧ P.1 ∪ P.2 ⊆ G.packingSupport y ∧
      Machine.rootedTreePair.runs
        (frameWord (graphWord G) (frameWord (natWord r.val) (G.arcsWord (G.packingSupport y))))
        (G.packedUnionWord P)
  let pick (y : Fin N.m → ℚ) : Pair G := if h : ∃ P, good y P then h.choose else (∅,∅)
  have hPick (a : N.PeelItem) (ha : a ∈ xs) : good a.1 (pick a.1) := by
    have hex : ∃ P, good a.1 P := Machine.runs_rootedTreePair G r (G.packingSupport a.1)
      (G.packingSupport_cut r a.1 (hxs.1 a ha).2.1 (hxs.1 a ha).2.2)
    simpa only [pick,dite_eq_left hex] using hex.choose_spec
  let w : Mix (Arcs G) := xs.map fun a => ((pick a.1).1 ∪ (pick a.1).2,a.2)
  have hw : distribution w := by
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (hxs.1 b hb).1.le
    · simpa only [w,List.map_map,Function.comp_def] using hxs.2.1
  have hdom : G.dominated (realPoint g) r w := by
    refine ⟨hw,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨ha,hb,hd⟩ := (hPick b hb).1
      exact ⟨_,_,ha,hb,hd,rfl⟩
    · intro a
      let i := G.bidirectedArc.symm a
      have hb : (p i : ℝ) = realPoint g a.1 := by
        simp only [p,Graph.packingCapacities,i,Equiv.apply_symm_apply,realPoint]
      have hBound (b : N.PeelItem) (hm : b ∈ xs) :
          (if a ∈ (pick b.1).1 ∪ (pick b.1).2 then (1:ℝ) else 0) ≤ (b.1 i : ℝ) := by
        by_cases ha : a ∈ (pick b.1).1 ∪ (pick b.1).2
        · have hs : 0 < b.1 i := (mem_filter.mp ((hPick b hm).2.1 ha)).2
          rcases (hxs.1 b hm).2.1 i with h | h
          · exact (hs.ne' h).elim
          · simp [ha,h]
        · rcases (hxs.1 b hm).2.1 i with h | h <;> simp [ha,h]
      have hsum_cast (u : List N.PeelItem) :
          (((u.map fun b => b.2 * b.1 i).sum : ℚ) : ℝ) =
            (u.map fun b => (b.2 : ℝ) * (b.1 i : ℝ)).sum := by
        induction u with
        | nil => simp
        | cons b bs ih => simp [ih]
      rw [← hb,← hxs.2.2 i,hsum_cast]
      unfold mean
      simp only [w,List.map_map,Function.comp_def]
      exact List.sum_le_sum fun b hm =>
        mul_le_mul_of_nonneg_left (hBound b hm) (by exact_mod_cast (hxs.1 b hm).1.le)
  let shared := frameWord (graphWord G) (natWord r.val)
  let args := frameWord N.word (N.capacityWord p)
  let prepared := frameWord shared args
  have hPrep := Machine.runs_preparePacking G g r
  have hShared := Machine.runs_keepFrameContext shared args
  have hArgs := Machine.runs_takeFramePayload shared args
  have hSolved := Machine.runs_compose _ _ _ _ _ hArgs hsolve
  have hRender := Machine.runs_renderPacking G r xs pick (fun a ha => (hPick a ha).2.2)
  have hOut : mixWord G.packedUnionWord (xs.map (fun a => (pick a.1,a.2))) = mixWord G.arcsWord w := by
    simp only [mixWord,listWord,w,List.length_map,List.flatMap_map,Graph.packedUnionWord]
  rw [hOut] at hRender
  refine ⟨w,?_,hdom,G.mean_arcPrice_le hdom⟩
  exact Machine.runs_compose _ _ _ _ _ hPrep
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ prepared _ _ hShared hSolved) hRender)

/-- The polynomial output lists the packing masks and their rational probabilities. -/
theorem dominated_marginals :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (r : V G), G.ordinary (realPoint g) →
      ∃ w, M.runs (graphWord G ++ guideWord g ++ natWord r.val) (mixWord G.arcsWord w) ∧
        G.dominated (realPoint g) r w ∧ mean w G.arcPrice ≤ 2*G.z (realPoint g) :=
  ⟨Machine.arcPacking,Machine.runs_arcPacking⟩

end WeightedECSS
