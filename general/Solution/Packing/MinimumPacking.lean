module

public import Solution.Packing.Algorithm
import Solution.Exchanges.MoveFaceEncoding
import Solution.Flow.EnteringArcs
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.GraphRows
import Solution.Machines.WordTransforms
import Solution.Packing.CommonBases
import Solution.Packing.Hull
import Mathlib.Tactic

/-! Minimize arc cost in the rooted cut polytope, then extract a pair of trees. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def pricedPacking (G : Graph) (r : V G) : RootedPurchaseNetwork := G.bidirectedPurchase r univ univ

private def encodePricedPacking : Machine :=
  let graph := Machine.keepFrameContext
  let root := Machine.takeFramePayload
  let n := graph.compose Machine.edgeCount
  let network := (graph.pairOutput (n.pairOutput n)).compose Machine.encodeBidirectedPurchase
  (root.pairOutput network).compose Machine.installRoot

private theorem runs_encodePricedPacking (G : Graph) (r : V G) :
    encodePricedPacking.runs (frameWord (graphWord G) (natWord r.val)) (pricedPacking G r).word := by
  let A : Edges G := univ
  let w := frameWord (graphWord G) (natWord r.val)
  have hg := Machine.runs_keepFrameContext (graphWord G) (natWord r.val)
  have hr := Machine.runs_takeFramePayload (graphWord G) (natWord r.val)
  have hm : Machine.edgeCount.runs (graphWord G) (setWord A) := by
    simpa [setWord,A] using (Machine.runs_edgeCount G [])
  have hA := Machine.runs_compose _ _ _ _ _ hg hm
  have hn := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hA hA)) (Machine.runs_encodeBidirectedPurchase G r.pos A A)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hr hn)
    (Machine.runs_installRoot (G.bidirectedPurchase ⟨0,r.pos⟩ A A) r)

def Machine.minimumPacking : Machine :=
  let graph := Machine.keepFrameContext
  let root := Machine.takeFramePayload
  let mask := encodePricedPacking.compose Machine.minimumRootedPurchase
  (graph.pairOutput (root.pairOutput mask)).compose Machine.rootedTreePair

variable (G : Graph)

private def packingIncidence (Y : Arcs G) (a : Fin (G.m+G.m)) : ℚ := if G.bidirectedArc a ∈ Y then 1 else 0

private theorem pricedPacking_cut (r : V G) (Y : Arcs G) (S : Shore G) :
    directedCutValue (pricedPacking G r).tail (pricedPacking G r).head (packingIncidence G Y) S =
      (enteringArcs G Y S).card := by
  rw [← directedCutValue_incidence G]
  unfold directedCutValue
  exact Fintype.sum_equiv G.bidirectedArc _ _ (fun _ => rfl)

theorem Graph.packing_incoming_card (r : V G) (Y : Arcs G) (hY : G.packing r Y)
    (S : Shore G) (hS : S.Nonempty) (hr : r ∉ S) : 2 ≤ (enteringArcs G Y S).card := by
  have h := G.packing_rows_cut (G.packing_rows_indicator hY) S hS hr
  rw [directedCutValue_eq_sum_entering G,G.sum_arcIndicator] at h
  have he : Y ∩ enteringArcs G univ S = enteringArcs G Y S := by
    ext a
    simp [mem_enteringArcs]
  rw [he] at h
  exact_mod_cast h

private theorem pricedPacking_feasible (r : V G) (Y : Arcs G) (hY : G.packing r Y) :
    (pricedPacking G r).feasible (packingIncidence G Y) := by
  refine ⟨?_,?_⟩
  · intro a
    by_cases h : G.bidirectedArc a ∈ Y <;> simp [h,packingIncidence,pricedPacking,Graph.bidirectedPurchase]
  · intro S hS hr
    rw [pricedPacking_cut G r Y S]
    change (2 : ℚ) ≤ _
    exact_mod_cast G.packing_incoming_card r Y hY S hS hr

private theorem pricedPacking_price (r : V G) (p : Fin (G.m+G.m) → ℚ) (hb : ∀ a, p a = 0 ∨ p a = 1) :
    ((∑ a, (pricedPacking G r).price a * p a : ℚ) : ℝ) = G.arcPrice (G.packingSupport p) := by
  rw [Rat.cast_sum,Graph.arcPrice,Graph.packingSupport,sum_filter]
  apply Fintype.sum_equiv G.bidirectedArc
  intro a
  rcases hb a with h | h <;> simp [pricedPacking,Graph.bidirectedPurchase,h]

private theorem support_of_packing (Y : Arcs G) :
    G.packingSupport (packingIncidence G Y) = Y := by
  ext a
  by_cases h : a ∈ Y <;> simp [Graph.packingSupport,packingIncidence,h]

theorem Machine.runs_minimumPacking (r : V G) (hf : G.feasible univ) :
    ∃ D, Machine.minimumPacking.runs (frameWord (graphWord G) (natWord r.val)) (G.arcsWord D) ∧
      G.packing r D ∧ ∀ Y, G.packing r Y → G.arcPrice D ≤ G.arcPrice Y := by
  let N := pricedPacking G r
  let F := G.packingNetwork r
  obtain ⟨Y,hY⟩ := G.exists_packing_of_feasible r hf
  obtain ⟨p,hp,hb,hMin,hM⟩ := Machine.runs_minimumRootedPurchase N ⟨_,pricedPacking_feasible G r Y hY⟩
  have hOn (a : Fin F.m) : F.enabled a = true := by simp [F,Graph.packingNetwork,Graph.bidirectedPurchase]
  have hFree : F.feasible p := hp
  have hcut := G.packingSupport_cut r p hb ((F.feasible_unit_iff hOn p).mp hFree)
  obtain ⟨P,hP,hSub,hPair⟩ := Machine.runs_rootedTreePair G r (G.packingSupport p) hcut
  obtain ⟨hA,hB,hdisj⟩ := hP
  let D := P.1 ∪ P.2
  have hMask : G.arcsWord (G.packingSupport p) = List.ofFn (fun a => decide (0 < p a)) := by
    rw [arcsWord_ofFn]
    congr 1
    funext a
    exact decide_eq_decide.mpr (by simp [Graph.packingSupport])
  rw [← hMask] at hM
  let w := frameWord (graphWord G) (natWord r.val)
  have hm := Machine.runs_compose _ _ _ _ _ (runs_encodePricedPacking G r) hM
  have hRows := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_keepFrameContext (graphWord G) (natWord r.val))
    (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_takeFramePayload (graphWord G) (natWord r.val)) hm)
  refine ⟨D,Machine.runs_compose _ _ _ _ _ hRows hPair,⟨P.1,P.2,hA,hB,hdisj,rfl⟩,?_⟩
  intro T hT
  let q := packingIncidence G T
  have hq : N.feasible q := pricedPacking_feasible G r T hT
  have hq' : ∀ a, q a = 0 ∨ q a = 1 := fun a => by unfold q packingIncidence; split <;> simp
  have hle : ((∑ a, N.price a * p a : ℚ) : ℝ) ≤ ((∑ a, N.price a * q a : ℚ) : ℝ) := by
    exact_mod_cast hMin q hq
  rw [pricedPacking_price G r p hb,pricedPacking_price G r q hq',support_of_packing G T] at hle
  apply le_trans _ hle
  exact sum_le_sum_of_subset_of_nonneg hSub fun a _ _ => by exact_mod_cast G.nonneg a.1

end WeightedECSS
