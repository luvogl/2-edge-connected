module

public import Model
public import Solution.Machines.QueryFields
import Solution.Graph.QueryOperations
import Solution.Machines.Composition
import Solution.Machines.FiniteLookup
import Solution.Machines.GraphValues
import Solution.Optimization.ExactLPBridge
import Solution.Optimization.RationalQueries
import Solution.Optimization.VectorArithmetic
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutMinimum
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutLPEncoding
import all Solution.Optimization.ExactLP.Separation.OrdinaryCutRelaxation
import all Solution.Optimization.ExactLP.Separation.PairCutContractionEncoding
import all Solution.Optimization.ExactLP.WordEncoding
import Mathlib.Tactic

/-! Read a minimum cut between two fixed vertices from the exact cut LP.
Loop labels have zero contribution and are encoded at zero capacity. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

private structure PairInput where
  G : Graph
  hn : 2 ≤ G.n
  s : V G
  t : V G

private def PairInput.word (d : PairInput) : Word :=
  frameWord (graphWord d.G) (frameWord (natWord d.s.val) (natWord d.t.val))

private def PairInput.ends (d : PairInput) (e : E d.G) : V d.G × V d.G :=
  if (d.G.ends e).1 = (d.G.ends e).2 then (⟨0,by have := d.hn; omega⟩,⟨1,by have := d.hn; omega⟩) else d.G.ends e

private def PairInput.weight (d : PairInput) (e : E d.G) : ℚ :=
  if (d.G.ends e).1 = (d.G.ends e).2 then 0 else d.G.c e

@[reducible] private def PairInput.lpGraph (d : PairInput) : ExactLP.Instance where
  n := d.G.n
  f := 0
  m := d.G.m
  two_vertices := d.hn
  free := Fin.elim0
  link := d.ends
  link_loopless := fun e => by by_cases h : (d.G.ends e).1 = (d.G.ends e).2 <;> simp [ends,h,Fin.val_inj]
  forest := fun i => i.elim0

private abbrev PairLabel := (d : PairInput) × E d.G
private def pairLabel (z : PairLabel) : Word := frameWord (List.replicate z.2.val true) z.1.word

private def labelLoops : WordQuery pairLabel (fun z => [decide ((z.1.G.ends z.2).1 = (z.1.G.ends z.2).2)]) :=
  let raw := WordQuery.id pairLabel
  let ends := raw.left.endTicks (G := fun z : PairLabel => z.1.G) (e := fun z => z.2) raw.right.left
  (ends.left.natValue.eqNat ends.right.natValue).castOutput fun z => by
    congr 1

private def labelEnds : WordQuery pairLabel (fun z => natWord (z.1.ends z.2).1.val ++ natWord (z.1.ends z.2).2.val) :=
  let raw := WordQuery.id pairLabel
  let ends := raw.left.endTicks (G := fun z : PairLabel => z.1.G) (e := fun z => z.2) raw.right.left
  (labelLoops.choose (WordQuery.const pairLabel (natWord 0 ++ natWord 1))
    (ends.left.natValue.append ends.right.natValue)).castOutput fun z => by
      by_cases h : (z.1.G.ends z.2).1 = (z.1.G.ends z.2).2 <;> simp [PairInput.ends,h]

private def labelWeight : WordQuery pairLabel (fun z => ratWord (z.1.weight z.2)) :=
  let raw := WordQuery.id pairLabel
  let prices : WordQuery pairLabel (fun z => vectorWord z.1.G.c) := raw.right.left.mapOutput Machine.graphPriceVector
    (fun z => by simpa only [List.append_nil] using Machine.runs_graphPriceVector z.1.G [])
  let price := raw.left.ratAt (n := fun z : PairLabel => z.1.G.m) (i := fun z => z.2) (values := fun z => z.1.G.c) prices
  (labelLoops.choose (WordQuery.const pairLabel (ratWord 0)) price).castOutput fun z => by
    by_cases h : (z.1.G.ends z.2).1 = (z.1.G.ends z.2).2 <;> simp [PairInput.weight,h]

private def exactGraphWord : WordQuery PairInput.word (fun d => ExactLP.graphWord d.lpGraph) :=
  let raw := WordQuery.id PairInput.word
  let n := raw.left.vertexTicks (G := PairInput.G)
  let m := raw.left.edgeTicks (G := PairInput.G)
  let rows := (m.pair raw).indexed (n := fun d => d.G.m) (dataWord := PairInput.word)
    (entry := fun d e => natWord (d.ends e).1.val ++ natWord (d.ends e).2.val) labelEnds
  let header := (n.append (WordQuery.const PairInput.word (false :: natWord 0))).append m.natValue
  (header.append rows).castOutput fun d => by
    simp [ExactLP.graphWord,PairInput.lpGraph,List.append_assoc,List.flatten_eq_flatMap, List.ofFn_eq_map,
      List.flatMap_map,Function.comp_def,ExactLP.natWord,natWord]

private def exactCapacityWord : WordQuery PairInput.word (fun d => ExactLP.pointWord (G := d.lpGraph) d.weight) :=
  let raw := WordQuery.id PairInput.word
  let m := raw.left.edgeTicks (G := PairInput.G)
  ((m.pair raw).indexed (n := fun d => d.G.m) (dataWord := PairInput.word)
    (entry := fun d e => ratWord (d.weight e)) labelWeight).castOutput fun d => by
      simp only [ExactLP.pointWord,ExactLP.ratWord_eq,List.flatten_eq_flatMap,List.ofFn_eq_map,List.flatMap_map,
        Function.comp_def,PairInput.lpGraph,id_eq]

private def exactRequest : WordQuery PairInput.word (fun d => ExactLP.ordinaryCutRequestWord d.lpGraph d.weight d.s d.t) :=
  let raw := WordQuery.id PairInput.word
  (exactGraphWord.pair (exactCapacityWord.pair raw.right)).castOutput fun d => by
    simp only [PairInput.word,ExactLP.ordinaryCutRequestWord,ExactLP.pairedAddressWord,ExactLP.slackContextWord,
      frameWord,ExactLP.natWord,natWord]

private theorem cut_price_eq (d : PairInput) (S : Shore d.G) :
    ExactLP.ordinaryCutValue d.lpGraph d.weight S = d.G.price (d.G.cut univ S) := by
  have hZero : (d.lpGraph.cutFree S).card = 0 := by
    apply card_eq_zero.mpr
    ext e
    exact e.elim0
  change ((d.lpGraph.cutFree S).card : ℚ) + d.lpGraph.mass d.weight (d.lpGraph.cutLinks S) = _
  rw [hZero,Nat.cast_zero,zero_add]
  change (∑ e ∈ (univ : Edges d.G).filter (fun e => d.lpGraph.crosses S (d.lpGraph.link e)),d.weight e) =
    ∑ e ∈ (univ : Edges d.G).filter (fun e => ¬ ((d.G.ends e).1 ∈ S ↔ (d.G.ends e).2 ∈ S)),d.G.c e
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : (d.G.ends e).1 = (d.G.ends e).2
  · simp [PairInput.weight,h]
  · have hc : d.lpGraph.crosses S (d.lpGraph.link e) ↔ ¬ ((d.G.ends e).1 ∈ S ↔ (d.G.ends e).2 ∈ S) := by
      simp only [ExactLP.Instance.crosses,ExactLP.crossesShore,PairInput.lpGraph,PairInput.ends,ite_eq_right h]
      tauto
    by_cases he : (d.G.ends e).1 ∈ S ↔ (d.G.ends e).2 ∈ S
    · have hN := fun h' => (hc.mp h') he
      rw [ite_eq_right hN,ite_eq_right (not_not.mpr he)]
    · rw [ite_eq_left (hc.mpr he),ite_eq_left he,PairInput.weight,ite_eq_right h]

/-- The output contains the minimum price and the shore containing `s`. -/
def MachinePairMinimum : Machine := exactRequest.machine.compose ExactLP.ordinaryPairMinimumMachine.toMachine

theorem pair_minimum (G : Graph) (hn : 2 ≤ G.n) (s t : V G) (hne : s ≠ t) :
    ∃ S : Shore G, s ∈ S ∧ t ∉ S ∧
      MachinePairMinimum.runs (frameWord (graphWord G) (frameWord (natWord s.val) (natWord t.val)))
        (frameWord (ratWord (G.price (G.cut univ S))) (setWord S)) ∧
      ∀ R : Shore G, s ∈ R → t ∉ R → G.price (G.cut univ S) ≤ G.price (G.cut univ R) := by
  let d : PairInput := ⟨G,hn,s,t⟩
  have hNon (e : E G) : 0 ≤ d.weight e := by
    unfold PairInput.weight
    split
    · rfl
    · exact G.nonneg e
  obtain ⟨S,hS,hT,hMin,hRun⟩ := ExactLP.ordinary_pair_minimum_machine_computes d.lpGraph d.weight hNon s t hne
  have hOut : ExactLP.slackContextWord (ExactLP.ratWord (ExactLP.ordinaryCutValue d.lpGraph d.weight S)) (ExactLP.shoreWord S) =
      frameWord (ratWord (G.price (G.cut univ S))) (setWord S) := by
    rw [cut_price_eq d S,ExactLP.ratWord_eq]
    rfl
  rw [hOut] at hRun
  refine ⟨S,hS,hT,Machine.runs_compose _ _ _ _ _ (exactRequest.runs d)
    (ExactLP.ordinaryPairMinimumMachine.runs_toMachine hRun),?_⟩
  intro R hR hNot
  rw [← cut_price_eq d S,← cut_price_eq d R]
  exact hMin R hR hNot

end WeightedECSS.Frontier
