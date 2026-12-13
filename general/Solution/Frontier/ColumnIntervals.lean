module

public import Solution.Frontier.ColumnPriorities
import Mathlib.Tactic

/-! The table compares exactly the leaves of the expanded root. Its
extremal ranks therefore give the intervals of the route proof. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

abbrev Leaf := x.frontierRoutes.Leaf

lemma table_precedes (u v : x.Leaf) :
    x.columnTable.precedes u.val v.val ↔ x.frontierRoutes.order.precedes u v := by
  simp only [ColumnTable.precedes,LaminarLeafOrder.precedes,columnTable,FrontierRoutes.order,
    RepresentativeRanks.leafOrder,RepresentativeRanks.mem_projected]
  rfl

lemma predecessor_image (v : x.Leaf) :
    (x.frontierRoutes.order.predecessors v).image Subtype.val = x.columnTable.predecessors v.val := by
  ext w
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨u.property,(x.table_precedes u v).mpr (mem_filter.mp hu).2⟩
  · intro hm
    obtain ⟨hw,hp⟩ := mem_filter.mp hm
    let u : x.Leaf := ⟨w,hw⟩
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,(x.table_precedes u v).mp hp⟩,rfl⟩

lemma table_rank (v : x.Leaf) :
    (x.columnTable.predecessors v.val).card = x.frontierRoutes.order.rank v := by
  rw [← x.predecessor_image v,Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

@[reducible, expose] def rangeJob (i : x.Column) : ColumnTable.RangeJob :=
  ⟨x.columnTable,x.column i,x.column_good i⟩

lemma table_range (i : x.Column) :
    (x.rangeJob i).ranks = x.frontierRoutes.order.rangeOf i := by
  ext n
  refine ⟨?_,?_⟩
  · intro hm
    obtain ⟨v,hv,he⟩ := mem_image.mp hm
    have hF : v ∈ x.column i := hv
    let l : x.Leaf := ⟨v,x.modelRanks.shore_inside i hF⟩
    have hl : l ∈ x.modelRanks.projected i := (x.modelRanks.mem_projected _ _).mpr hF
    exact mem_image.mpr ⟨l,hl,(x.table_rank l).symm.trans he⟩
  · intro hm
    obtain ⟨v,hv,he⟩ := mem_image.mp hm
    have hv' : v.val ∈ x.column i := (x.modelRanks.mem_projected _ _).mp hv
    exact mem_image.mpr ⟨v.val,hv',(x.table_rank v).trans he⟩

lemma table_start (i : x.Column) : (x.rangeJob i).lo = x.frontierRoutes.order.start i := by
  have hn : (x.frontierRoutes.order.rangeOf i).Nonempty :=
    (x.modelRanks.projected_nonempty i).image x.frontierRoutes.order.rank
  rw [LaminarLeafOrder.start,dite_eq_left hn,ColumnTable.RangeJob.lo]
  let S : {S : Finset ℕ // S.Nonempty} := ⟨(x.rangeJob i).ranks,(x.rangeJob i).ranks_ne⟩
  let T : {S : Finset ℕ // S.Nonempty} := ⟨x.frontierRoutes.order.rangeOf i,hn⟩
  have he : S = T := Subtype.ext (x.table_range i)
  exact congrArg (fun (t : {S : Finset ℕ // S.Nonempty}) => t.val.min' t.property) he

lemma table_finish (i : x.Column) : (x.rangeJob i).hi = x.frontierRoutes.order.finish i := by
  have hn : (x.frontierRoutes.order.rangeOf i).Nonempty :=
    (x.modelRanks.projected_nonempty i).image x.frontierRoutes.order.rank
  rw [LaminarLeafOrder.finish,dite_eq_left hn,ColumnTable.RangeJob.hi]
  let S : {S : Finset ℕ // S.Nonempty} := ⟨(x.rangeJob i).ranks,(x.rangeJob i).ranks_ne⟩
  let T : {S : Finset ℕ // S.Nonempty} := ⟨x.frontierRoutes.order.rangeOf i,hn⟩
  have he : S = T := Subtype.ext (x.table_range i)
  exact congrArg (fun (t : {S : Finset ℕ // S.Nonempty}) => t.val.max' t.property + 1) he

@[reducible, expose] def rankData : Word := frameWord x.columnTable.rankTable x.pivotData

def rankDataQuery : WordQuery pivotData rankData :=
  (tableQuery.pipe (ColumnTable.allRanks.reindex columnTable)).pair (WordQuery.id pivotData)

@[reducible, expose] def rankRead (r : ReadColumn) : Word :=
  frameWord (List.replicate r.2.val true) r.1.rankData

def rankRecord : WordQuery rankRead (fun r => r.1.repRecord r.2) :=
  let raw := WordQuery.id rankRead
  (raw.left.pair raw.right.right).pipe pivotAt

def rankEndpoints : WordQuery rankRead (fun r =>
    frameWord (List.replicate (r.1.frontierRoutes.routes.start r.2).val true)
      (List.replicate (r.1.frontierRoutes.routes.finish r.2).val true)) :=
  let raw := WordQuery.id rankRead
  let c : WordQuery rankRead (fun r => setWord (r.1.column r.2)) :=
    rankRecord.right.right.right.left.castOutput fun r => congrArg setWord (r.1.columnRecord_shore r.2)
  let result := (c.pair raw.right.left).pipe (ColumnTable.RangeJob.endpoints.reindex
    (fun r : ReadColumn => r.1.rangeJob r.2))
  result.castOutput fun r => by
    change frameWord (List.replicate (r.1.rangeJob r.2).lo true)
      (List.replicate (r.1.rangeJob r.2).hi true) =
      frameWord (List.replicate (r.1.frontierRoutes.order.start r.2) true)
        (List.replicate (r.1.frontierRoutes.order.finish r.2) true)
    rw [r.1.table_start,r.1.table_finish]

end WeightedECSS.Frontier.FrontierInput.GuessJob
