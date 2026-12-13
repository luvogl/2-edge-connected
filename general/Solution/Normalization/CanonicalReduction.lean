module

public import Solution.Normalization.Representatives
import Solution.Normalization.Cuts

/-! The quotient retains every nonloop label in input order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

abbrev QuotientVertex (G : Graph) := Fin G.representatives.card

@[expose] def quotientEnds (e : E G) : QuotientVertex G × QuotientVertex G :=
  (G.quotientVertex (G.ends e).1,G.quotientVertex (G.ends e).2)

@[expose] def keptLabels : Edges G :=
  univ.filter fun e => (G.quotientEnds e).1 ≠ (G.quotientEnds e).2

lemma keptLabels_iff (e : E G) :
    e ∈ G.keptLabels ↔ (G.quotientEnds e).1 ≠ (G.quotientEnds e).2 := by
  simp [keptLabels]

@[expose] def retainedEdge (i : Fin G.keptLabels.card) : E G :=
  G.keptLabels.orderEmbOfFin rfl i

lemma retainedEdge_strictMono : StrictMono G.retainedEdge :=
  (G.keptLabels.orderEmbOfFin rfl).strictMono

lemma retainedEdge_mem (i : Fin G.keptLabels.card) : G.retainedEdge i ∈ G.keptLabels :=
  orderEmbOfFin_mem _ _ _

lemma retainedEdge_preimage {e : E G} (he : e ∈ G.keptLabels) : ∃ i, G.retainedEdge i = e := by
  rw [← Finset.image_orderEmbOfFin_univ G.keptLabels rfl] at he
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  exact ⟨i,hi⟩

@[expose] def canonicalGraph : Graph where
  n := G.representatives.card
  m := G.keptLabels.card
  ends := fun e => G.quotientEnds (G.retainedEdge e)
  c := fun e => G.c (G.retainedEdge e)
  nonneg := fun e => G.nonneg (G.retainedEdge e)

@[expose] def canonicalReduction : Reduction G G.canonicalGraph :=
  ⟨G.quotientVertex,G.retainedEdge⟩

theorem canonicalReduction_valid : G.canonicalReduction.valid G := by
  refine ⟨G.quotientVertex_surjective,G.retainedEdge_strictMono,G.quotientVertex_eq_iff,
    G.quotientVertex_order,fun e => ⟨rfl,(G.keptLabels_iff _).mp (G.retainedEdge_mem e),rfl⟩,?_⟩
  intro e he
  obtain ⟨i,hi⟩ := G.retainedEdge_preimage ((G.keptLabels_iff _).mpr he)
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩

theorem canonicalGraph_normal : G.canonicalGraph.normal :=
  ⟨G.canonicalReduction.free_forest G.canonicalReduction_valid,
    fun e => (G.keptLabels_iff _).mp (G.retainedEdge_mem e)⟩

end WeightedECSS.Graph
