module

public import Solution.Packing.OutputEncoding
import all Solution.Packing.Existence
import Solution.Packing.ArcExpectations
import Solution.Machines.Composition
import Solution.Machines.FrameOperations

/-! The arborescence packing certificate, from guide capacities to rooted pairs. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Flow

noncomputable def Machine.arborescencePackingWith (framed : Bool) : Machine :=
  let render := if framed then Machine.renderPackingRecords else Machine.renderPacking
  Machine.preparePacking.compose
    ((Machine.keepFrameContext.pairOutput (Machine.takeFramePayload.compose Machine.cutMixture)).compose render)

noncomputable def Machine.arborescencePacking : Machine := Machine.arborescencePackingWith false

theorem Machine.runs_arborescencePackingWith (framed : Bool) :
    ∀ (G : Graph) (K : ℚ) (x : Guide G) (r : V G), G.context K (realPoint x) →
      ∃ w, G.packing (realPoint x) r w ∧ mean w G.arcPrice ≤ 2*G.z (realPoint x) ∧
        (Machine.arborescencePackingWith framed).runs (graphWord G ++ guideWord x ++ natWord r.val) (packingOutput G w framed) := by
  classical
  intro G K g r hx
  let N := G.packingNetwork r
  let p := G.packingCapacities g
  have hEnabled (a : Fin N.m) : N.enabled a = true := by simp [N,Graph.packingNetwork,Graph.bidirectedPurchase]
  have hPrice (a : Fin N.m) : N.price a = 0 := by simp [N,Graph.packingNetwork,Graph.bidirectedPurchase]
  have hDemand : N.demand = 2 := rfl
  have hp := (N.feasible_unit_iff hEnabled p).mp (G.packingCapacities_feasible r g hx.2.2.2.2)
  obtain ⟨xs,_,hMix,hSolver⟩ := Machine.runs_cutMixture N hEnabled hPrice hDemand p hp
  let good (y : Fin N.m → ℚ) (P : Pair G) : Prop :=
    G.packedPair r P ∧ P.1 ∪ P.2 ⊆ G.packingSupport y ∧
      Machine.rootedTreePair.runs (frameWord (graphWord G) (frameWord (natWord r.val) (G.arcsWord (G.packingSupport y))))
        (G.pairWord P)
  let pick (y : Fin N.m → ℚ) : Pair G := if h : ∃ P, good y P then h.choose else (∅,∅)
  have hPick (a : N.PeelItem) (ha : a ∈ xs) : good a.1 (pick a.1) := by
    have hExist : ∃ P, good a.1 P := Machine.runs_rootedTreePair G r (G.packingSupport a.1)
      (G.packingSupport_cut r a.1 (hMix.1 a ha).2.1 (hMix.1 a ha).2.2)
    simpa only [pick,dite_eq_left hExist] using hExist.choose_spec
  let w : Mix (Pair G) := xs.map (fun a => (pick a.1,a.2))
  have hDistribution : distribution w := by
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (hMix.1 b hb).1.le
    · simpa only [w,List.map_map,Function.comp_def] using hMix.2.1
  have hPack : G.packing (realPoint g) r w := by
    refine ⟨hDistribution,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (hPick b hb).1
    · intro a
      let i := G.bidirectedArc.symm a
      have hBase : (p i : ℝ) = if a.1 ∈ G.free then 1 else realPoint g a.1 := by
        simp only [p,Graph.packingCapacities,i,Equiv.apply_symm_apply,realPoint]
        split <;> simp_all
      have hBound (z : N.PeelItem) (hz : z ∈ xs) :
          (if a ∈ (pick z.1).1 ∪ (pick z.1).2 then (1:ℝ) else 0) ≤ (z.1 i : ℝ) := by
        by_cases hmem : a ∈ (pick z.1).1 ∪ (pick z.1).2
        · have hSupport := (hPick z hz).2.1 hmem
          have hPos : 0 < z.1 i := (mem_filter.mp hSupport).2
          rcases (hMix.1 z hz).2.1 i with h | h
          · exact (hPos.ne' h).elim
          · simp only [hmem,ite_true,h,Rat.cast_one,le_rfl]
        · rcases (hMix.1 z hz).2.1 i with h | h <;> simp [hmem,h]
      have hsum_cast (u : List N.PeelItem) :
          (((u.map fun b => b.2 * b.1 i).sum : ℚ) : ℝ) =
            (u.map fun b => (b.2:ℝ)*(b.1 i:ℝ)).sum := by
        induction u with
        | nil => simp
        | cons b bs ih => simp [ih]
      rw [← hBase,← hMix.2.2 i,hsum_cast]
      unfold mean
      simp only [w,List.map_map,Function.comp_def]
      exact List.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hBound z hz) (by exact_mod_cast (hMix.1 z hz).1.le)
  let shared := frameWord (graphWord G) (natWord r.val)
  let args := frameWord N.word (N.capacityWord p)
  let prepared := frameWord shared args
  have hPrep := Machine.runs_preparePacking G g r
  have hShared := Machine.runs_keepFrameContext shared args
  have hArgs := Machine.runs_takeFramePayload shared args
  have hSolved := Machine.runs_compose _ _ _ _ _ hArgs hSolver
  have hRender : (if framed then Machine.renderPackingRecords else Machine.renderPacking).runs
      (frameWord shared (wordBatch (xs.map N.peelItemWord))) (packingOutput G w framed) := by
    cases framed
    · simpa only [Bool.false_eq_true,ite_false,packingOutput] using
        Machine.runs_renderPacking G r xs pick (fun a ha => (hPick a ha).2.2)
    · simpa only [ite_true] using Machine.runs_renderPackingRecords G r xs pick (fun a ha => (hPick a ha).2.2)
  refine ⟨w,hPack,mean_arcPrice_le G hPack,?_⟩
  exact Machine.runs_compose _ _ _ _ _ hPrep
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ prepared _ _ hShared hSolved) hRender)

/-- lem:packing. Each entry explicitly lists both directed trees. -/
theorem arborescence_packing :
    ∃ M : Machine, ∀ (G : Graph) (K : ℚ) (x : Guide G) (r : V G), G.context K (realPoint x) →
      ∃ w, G.packing (realPoint x) r w ∧ mean w G.arcPrice ≤ 2*G.z (realPoint x) ∧
        M.runs (graphWord G ++ guideWord x ++ natWord r.val) (mixWord G.pairWord w) := by
  exact ⟨Machine.arborescencePacking, Machine.runs_arborescencePackingWith false⟩

end BoundedWeights
