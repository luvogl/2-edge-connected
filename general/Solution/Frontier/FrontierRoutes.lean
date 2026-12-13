module

public import Solution.Frontier.OrderedColumns
public import Solution.Frontier.PhysicalStopQueries
public import Solution.Frontier.DecodeFrontier
public import Solution.Frontier.ChosenRouteCost
public import Solution.Frontier.ComparisonRouteCost
import Mathlib.Tactic

/-! Form the route search for a particular exposure guess. The vertices
of the ordered root give the interval coordinates, and each eligible
column contributes one possible stop. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure FrontierRoutes where
  a : FrontierInput
  guess : Finset (Shore a.Expanded)
  ranks : RepresentativeRanks (a.demandFamily guess)

namespace FrontierRoutes
variable (p : FrontierRoutes)

abbrev Column := p.ranks.Column
abbrev Leaf := p.ranks.Leaf

lemma all_singletons (v : V p.a.Expanded) (hv : v ∈ p.a.expandedRoot) :
    ({v} : Shore p.a.Expanded) ∈ (p.a.demandFamily p.guess).columns :=
  mem_union_right _ (mem_image_of_mem _ hv)

@[reducible, expose] def order : LaminarLeafOrder p.Leaf p.Column := p.ranks.leafOrder p.all_singletons

@[expose] def physical (i : p.Column) : Shore p.a.G :=
  originalPart p.a.G p.a.heavyLabels (p.ranks.shore i)

@[expose] def score (i : p.Column) : ℚ :=
  if (p.physical i).Nonempty then (⟨p.a,p.physical i⟩ : FrontierInput.ExtendJob).localPrice else 0

lemma score_nonneg (i : p.Column) : 0 ≤ p.score i := by
  unfold score
  split
  · apply add_nonneg
    · change 0 ≤ (⟨p.a,p.physical i⟩ : FrontierInput.ExtendJob).statePrice
      unfold FrontierInput.ExtendJob.statePrice
      split
      · exact le_rfl
      · cases p.a.toStopData.best (p.physical i) with
        | none => exact le_rfl
        | some j =>
          apply add_nonneg <;> exact sum_nonneg (fun e _ => p.a.hD e)
    · apply mul_nonneg (by norm_num)
      apply sum_nonneg
      intro e _
      exact mul_nonneg (p.a.hD e) (p.a.subdivision.nonneg e)
  · exact le_rfl

@[expose] def inspected (i : p.Column) : Option (p.a.detects (p.ranks.shore i)).Split :=
  if p.ranks.shore i ∈ p.a.tested p.guess then (p.a.detects (p.ranks.shore i)).reply else none

@[expose] def usesVirtual (i : p.Column) (b : (p.a.detects (p.ranks.shore i)).Split) : Prop :=
  p.a.G.cut p.a.X (p.physical i) = ∅ ∧
    p.a.G.virtualCross p.a.X (originalPart p.a.G p.a.heavyLabels b.left) = 1

@[expose] def need (i : p.Column) : Bool :=
  (p.inspected i).elim false fun b => decide (¬ p.usesVirtual i b)

@[expose] def ready (i : p.Column) (e : E p.a.G) : Bool :=
  (p.inspected i).elim false fun b => decide (e ∈
    linksBetween p.a.G (originalPart p.a.G p.a.heavyLabels b.left)
      (originalPart p.a.G p.a.heavyLabels b.right) \ p.a.heavyLabels)

@[expose] def readyMem (i : p.Column) : Fin (p.a.G.m+1) → Bool :=
  Fin.lastCases false (p.ready i)

@[expose] def memoryPrice : Fin (p.a.G.m+1) → ℚ := Fin.lastCases 0 p.a.d

@[reducible, expose] def routes : SegmentRoutes where
  width := p.a.expandedRoot.card
  stops := (p.a.demandFamily p.guess).columns.card
  labels := p.a.G.m
  start i := ⟨p.order.start i,by
    obtain ⟨h,h'⟩ := p.order.interval_bounds (i := i) (p.ranks.projected_nonempty i)
    simp only [Fintype.card_coe] at h'
    omega⟩
  finish i := ⟨p.order.finish i,by
    obtain ⟨_,h'⟩ := p.order.interval_bounds (i := i) (p.ranks.projected_nonempty i)
    simp only [Fintype.card_coe] at h'
    omega⟩
  available i := decide (p.ranks.shore i ∈ p.a.allowed p.guess)
  advances i _ := (p.order.interval_bounds (i := i) (p.ranks.projected_nonempty i)).1
  demand := p.need
  works := p.readyMem
  no_empty i := by rw [readyMem,Fin.lastCases_last]
  base := p.score
  label := p.memoryPrice
  base_nonneg := p.score_nonneg
  label_nonneg i := Fin.lastCases (by simp [memoryPrice]) (fun e => by simpa [memoryPrice] using p.a.hD e) i

lemma interval_cover_of_frontier {F : Finset (Shore p.a.Expanded)} (hF : F ⊆ p.a.allowed p.guess)
    (hPart : Partition p.a.expandedRoot F) :
    ∃ l : List p.Column,
      SegmentWalk (fun i => (p.routes.start i).val) (fun i => (p.routes.finish i).val) 0 p.routes.width l ∧
      l.toFinset.image p.ranks.shore = F ∧ (∀ i ∈ l, p.routes.available i = true) := by
  let I : Finset p.Column := univ.filter (fun i => p.ranks.shore i ∈ F)
  have hI : I.image p.ranks.shore = F := by
    ext D
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      have hC : D ∈ (p.a.demandFamily p.guess).columns := mem_union_left _ (hF h)
      obtain ⟨i,hi⟩ := familyMember_exists _ hC
      change p.ranks.shore i = D at hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ h⟩,hi⟩
  have hSep (i : p.Column) (hi : i ∈ I) (j : p.Column) (hj : j ∈ I) (he : i ≠ j) :
      Disjoint (p.order.node i) (p.order.node j) := by
    have hh := hPart.disjoint _ ((mem_filter.mp hi).2) _ ((mem_filter.mp hj).2)
      (fun h => he (familyMember_injective _ h))
    exact disjoint_left.mpr fun v h h' =>
      disjoint_left.mp hh ((p.ranks.mem_projected i v).mp h) ((p.ranks.mem_projected j v).mp h')
  have hCov (v : p.Leaf) : ∃ i ∈ I, v ∈ p.order.node i := by
    obtain ⟨D,hD,hv⟩ := hPart.owner v.property
    obtain ⟨i,hi,he⟩ := mem_image.mp (hI.symm ▸ hD)
    exact ⟨i,hi,(p.ranks.mem_projected _ _).mpr (he.symm ▸ hv)⟩
  let c := p.order.segmentCover I (fun i _ => p.ranks.projected_nonempty i) hCov hSep
  obtain ⟨l,hW,he⟩ := c.to_walk
  change l.toFinset = I at he
  refine ⟨l,?_,he.symm ▸ hI,?_⟩
  · simpa only [c,LaminarLeafOrder.segmentCover,Fintype.card_coe] using hW
  · intro i hi
    have hm : i ∈ I := he ▸ List.mem_toFinset.mpr hi
    exact decide_eq_true (hF ((mem_filter.mp hm).2))

lemma partition_of_walk {l : List p.Column}
    (hW : SegmentWalk (fun i => (p.routes.start i).val) (fun i => (p.routes.finish i).val) 0 p.routes.width l) :
    Partition p.a.expandedRoot (l.toFinset.image p.ranks.shore) := by
  have hW' : SegmentWalk p.order.start p.order.finish 0 (Fintype.card p.Leaf) l := by
    simpa only [Fintype.card_coe] using hW
  obtain ⟨hCover,hDis⟩ := p.order.covered_by_walk hW' (fun i _ => p.ranks.projected_nonempty i)
  refine ⟨?_,?_,?_⟩
  · ext v
    refine ⟨?_,?_⟩
    · intro hv
      obtain ⟨D,hD,hvD⟩ := mem_biUnion.mp hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hD
      exact p.ranks.shore_inside i hvD
    · intro hv
      obtain ⟨i,hi,hvI⟩ := hCover ⟨v,hv⟩
      exact mem_biUnion.mpr ⟨p.ranks.shore i,mem_image_of_mem _ (List.mem_toFinset.mpr hi),
        (p.ranks.mem_projected i ⟨v,hv⟩).mp hvI⟩
  · intro D hD F hF hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hD
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hF
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    obtain ⟨m,hm⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hj)
    have hNe : k ≠ m := fun e => hn (congrArg p.ranks.shore (hk.symm.trans (e ▸ hm)))
    have hNodes : Disjoint (p.order.node i) (p.order.node j) := by
      rcases lt_or_gt_of_ne hNe with h | h
      · exact hk ▸ hm ▸ List.pairwise_iff_get.mp hDis k m h
      · exact hk ▸ hm ▸ (List.pairwise_iff_get.mp hDis m k h).symm
    exact disjoint_left.mpr fun v hv hv' =>
      disjoint_left.mp hNodes ((p.ranks.mem_projected i ⟨v,p.ranks.shore_inside i hv⟩).mpr hv)
        ((p.ranks.mem_projected j ⟨v,p.ranks.shore_inside i hv⟩).mpr hv')
  · intro D hD
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    exact p.ranks.shore_nonempty i

end FrontierRoutes
end WeightedECSS.Frontier
