module

public import Solution.Exchanges.ScanTouch
public import Solution.Exchanges.ScanCost
import Solution.Graph.ComponentEncoding
import Solution.Graph.Connectivity
import Solution.Graph.DegreeEncoding
import Solution.Machines.MaskTests
import Mathlib.Tactic

/-! Detect whether an edge joins two distinct bad parts at the current price. -/

public section
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

structure BadEndsInput where
  G : Graph
  D : Arcs G
  w : Mix (Arcs G)
  e : E G
  t : ℚ
  γ : ℚ

namespace BadEndsInput

@[expose] def word (a : BadEndsInput) : Word :=
  frameFields [graphWord a.G,a.G.arcsWord a.D,List.replicate a.e.val true,ratWord a.t,ratWord a.γ]
    (wordBatch (a.w.map (moveItem a.G)))

@[expose] def cheap (a : BadEndsInput) : Edges a.G := a.G.proj (a.G.cheapArcs a.D (a.t : ℝ))
@[expose] def part (a : BadEndsInput) (v : V a.G) : Shore a.G := a.G.component a.cheap v

private theorem part_mem (a : BadEndsInput) (v : V a.G) : a.part v ∈ a.G.priceParts a.D (a.t : ℝ) :=
  (a.G.mem_components_iff _ _).mpr ⟨v,rfl⟩

private theorem mem_part (a : BadEndsInput) (v : V a.G) : v ∈ a.part v :=
  (a.G.mem_component_iff _ _ _).mpr (a.G.joined_refl _ _)

private theorem eq_part (a : BadEndsInput) (v : V a.G) (S : Shore a.G)
    (hS : S ∈ a.G.priceParts a.D (a.t : ℝ)) (hv : v ∈ S) : S = a.part v := by
  obtain ⟨u,rfl⟩ := (a.G.mem_components_iff _ _).mp hS
  exact (a.G.component_eq_iff _ _ _).mpr ((a.G.mem_component_iff _ _ _).mp hv)

private theorem part_bad (a : BadEndsInput) (v : V a.G) :
    a.part v ∈ a.G.badParts a.D a.w (a.γ : ℝ) (a.t : ℝ) ↔ a.γ < a.G.touchWeight a.w a.t (a.part v) := by
  simp only [Graph.badParts,Finset.mem_filter,a.part_mem,true_and,← a.G.touchWeight_cast _ _ _ _ (a.part_mem v),
    Rat.cast_lt]

private theorem badEndpoint_iff (a : BadEndsInput) :
    a.G.badEndpoints a.D a.w (a.γ : ℝ) a.e (a.t : ℝ) ↔
      a.part (a.G.ends a.e).1 ≠ a.part (a.G.ends a.e).2 ∧
        a.γ < a.G.touchWeight a.w a.t (a.part (a.G.ends a.e).1) ∧
        a.γ < a.G.touchWeight a.w a.t (a.part (a.G.ends a.e).2) := by
  constructor
  · rintro ⟨S,hS,T,hT,hne,hL,hR⟩
    rw [a.eq_part _ S (Finset.mem_filter.mp hS).1 hL,a.eq_part _ T (Finset.mem_filter.mp hT).1 hR] at hne
    have hS' := a.eq_part _ S (Finset.mem_filter.mp hS).1 hL
    have hT' := a.eq_part _ T (Finset.mem_filter.mp hT).1 hR
    rw [hS',a.part_bad] at hS
    rw [hT',a.part_bad] at hT
    exact ⟨hne,hS,hT⟩
  · rintro ⟨hne,hL,hR⟩
    exact ⟨_,(a.part_bad _).mpr hL,_,(a.part_bad _).mpr hR,hne,a.mem_part _,a.mem_part _⟩

private def fields (a : BadEndsInput) : List Word :=
  [graphWord a.G,a.G.arcsWord a.D,List.replicate a.e.val true,ratWord a.t,ratWord a.γ]

private def packedRows (a : BadEndsInput) : Word := wordBatch (a.w.map (moveItem a.G))

private def field (i : ℕ) (hi : i < 5) : WordQuery word (fun a => a.fields[i]'(by simpa only
    [fields,List.length_cons,List.length_nil] using hi)) where
  machine := Machine.frameField i
  runs a := Machine.runs_frameField a.fields a.packedRows i _

private def graph : WordQuery word (fun a => graphWord a.G) := field 0 (by decide)
private def arcs : WordQuery word (fun a => a.G.arcsWord a.D) := field 1 (by decide)
private def index : WordQuery word (fun a => List.replicate a.e.val true) := field 2 (by decide)
private def threshold : WordQuery word (fun a => ratWord a.t) := field 3 (by decide)
private def cutoff : WordQuery word (fun a => ratWord a.γ) := field 4 (by decide)
private def rows : WordQuery word packedRows :=
  ⟨Machine.dropFrameFields 5,fun a => Machine.runs_dropFrameFields a.fields a.packedRows 5 (by simp [fields])⟩

private def componentTable : WordQuery word (fun a => wordBatch (List.ofFn fun v : V a.G => setWord (a.part v))) :=
  let mask : WordQuery word (fun a => setWord a.cheap) :=
    (graph.pair (threshold.pair arcs)).mapOutput Machine.cheapProjection fun a => Machine.runs_cheapProjection a.G a.D a.t
  (graph.append mask).mapOutput Machine.markedComponentMasks fun a => Machine.runs_markedComponentMasks a.G a.cheap

private def ends : WordQuery word (fun a =>
    frameWord (List.replicate (a.G.ends a.e).1.val true) (List.replicate (a.G.ends a.e).2.val true)) :=
  (index.pair graph).mapOutput Machine.edgeEndpointsAt fun a => Machine.runs_edgeEndpointsAt a.G a.e

private def badOne {v : (a : BadEndsInput) → V a.G}
    (S : WordQuery word (fun a => setWord (a.part (v a)))) :
    WordQuery word (fun a => [decide (a.γ < a.G.touchWeight a.w a.t (a.part (v a)))]) :=
  let context : WordQuery word (fun a => frameWord (scanTouchContext a.G a.t (a.part (v a))) a.packedRows) :=
    ((graph.pair (threshold.pair (S.pair (WordQuery.const word [])))).pair rows)
  let weight := context.mapOutput Machine.touchWeight fun a => Machine.runs_touchWeight a.G a.w a.t (a.part (v a))
  cutoff.lessRat weight

set_option maxHeartbeats 650000 in
private def query : WordQuery word (fun a => [decide (a.G.badEndpoints a.D a.w (a.γ : ℝ) a.e (a.t : ℝ))]) :=
  let l : WordQuery word (fun a => setWord (a.part (a.G.ends a.e).1)) :=
    ends.left.batchLookup (record := fun a v => setWord (a.part v)) componentTable
  let r : WordQuery word (fun a => setWord (a.part (a.G.ends a.e).2)) :=
    ends.right.batchLookup (record := fun a v => setWord (a.part v)) componentTable
  let eq : WordQuery word (fun a => [decide (a.part (a.G.ends a.e).1 = a.part (a.G.ends a.e).2)]) :=
    (l.pair r).mapOutput Machine.equalMasks fun a =>
      Machine.runs_equalMasks (a.part (a.G.ends a.e).1) (a.part (a.G.ends a.e).2)
  (eq.notBit.andBit ((badOne l).andBit (badOne r))).castOutput fun a => by
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,a.badEndpoint_iff]

end BadEndsInput

def Machine.badEndpoints : Machine := BadEndsInput.query.machine

theorem Machine.runs_badEndpoints (a : BadEndsInput) :
    Machine.badEndpoints.runs a.word [decide (a.G.badEndpoints a.D a.w (a.γ : ℝ) a.e (a.t : ℝ))] :=
  BadEndsInput.query.runs a

end WeightedECSS
