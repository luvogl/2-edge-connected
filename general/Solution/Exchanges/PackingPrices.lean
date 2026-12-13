module

public import Solution.Exchanges.PackingTrees
import Solution.Exchanges.MoveInput
import Solution.Flow.DirectedReachEncoding
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphValues
import Mathlib.Tactic

/-! Compute the rational packing cost and the local-search potential. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def Graph.arcSpend (G : Graph) (D : Arcs G) : ℚ := ∑ a ∈ D, G.c a.1

theorem Graph.arcSpend_cast (G : Graph) (D : Arcs G) : (G.arcSpend D : ℝ) = G.arcPrice D := by
  simp only [Graph.arcSpend,Graph.arcPrice,Rat.cast_sum]

def PackingInput.arcCost : WordQuery PackingInput.word (fun a => ratWord (a.G.arcSpend a.D)) :=
  let mask : WordQuery PackingInput.word (fun a => setWord (a.G.arcMask a.D)) :=
    PackingInput.arcs.castOutput fun a => a.G.arcsWord_arcMask a.D
  let src : WordQuery PackingInput.word (fun a => vectorWord a.G.c) :=
    (WordQuery.id PackingInput.word).mapOutput Machine.graphPriceVector (fun a => Machine.runs_graphPriceVector a.G _)
  let prices : WordQuery PackingInput.word (fun a => vectorWord fun i => a.G.c (a.G.bidirectedArc i).1) :=
    (src.append src).castOutput fun a => by
      change vectorWord a.G.c ++ vectorWord a.G.c = vectorWord ((a.G.c ∘ Prod.fst) ∘ a.G.bidirectedArc)
      simp only [vectorWord,a.G.ofFn_bidirectedArc (a.G.c ∘ Prod.fst),List.flatMap_append]
      rfl
  (mask.sumOn prices).castOutput fun a => by
    congr 1
    rw [Graph.arcMask,Graph.arcSpend,sum_filter,show a.D = univ.filter (· ∈ a.D) by simp,sum_filter]
    apply Fintype.sum_equiv a.G.bidirectedArc
    intro i
    simp only [mem_filter,mem_univ,true_and]

def Machine.packingPotential (h : ℚ) : Machine :=
  let cost := PackingInput.arcCost.machine
  let tree := PackingInput.minimumValue
  let ν := Machine.constantWord (ratWord (nu h))
  let rest := (ν.pairOutput tree).compose Machine.multiplyRat
  (cost.pairOutput rest).compose Machine.addRat

theorem Machine.runs_packingPotential (h : ℚ) (a : PackingInput) (hD : a.G.packing a.r a.D) (hn : a.G.normal) :
    ∃ p : ℚ, (p : ℝ) = a.G.potential h a.D ∧ (Machine.packingPotential h).runs a.word (ratWord p) := by
  obtain ⟨m,hm,_,hM⟩ := PackingInput.runs_minimumValue a hD hn
  let p := a.G.arcSpend a.D+nu h*m
  have he : (p : ℝ) = a.G.potential h a.D := by
    simp only [p,Rat.cast_add,Rat.cast_mul,a.G.arcSpend_cast,hm,Graph.potential]
  have hRest := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _
    (Machine.runs_constantWord a.word (ratWord (nu h))) hM) (Machine.runs_multiplyRat (nu h) m)
  exact ⟨p,he,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _
    (PackingInput.arcCost.runs a) hRest) (Machine.runs_addRat (a.G.arcSpend a.D) (nu h*m))⟩

end WeightedECSS
