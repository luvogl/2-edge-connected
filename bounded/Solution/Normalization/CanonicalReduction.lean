module

public import Solution.Normalization.Representatives
public import Solution.Normalization.BankSelection
import Solution.Normalization.Cuts
import Solution.Normalization.Optimum

/-! The normalized graph uses increasing representative and retained-label order. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

abbrev QuotientVertex (G : Graph) := Fin G.representatives.card

@[expose] def quotientEnds (e : E G) : QuotientVertex G × QuotientVertex G :=
  (G.quotientVertex (G.ends e).1,G.quotientVertex (G.ends e).2)

@[expose] def bankKey {α : Type} [LinearOrder α] (p : α × α) : α × α :=
  (min p.1 p.2,max p.1 p.2)

@[expose] def sameBank {α : Type} [LinearOrder α] (p q : α × α) : Prop :=
  p = q ∨ p = q.swap

instance {α : Type} [LinearOrder α] (p q : α × α) : Decidable (sameBank p q) := by
  unfold sameBank
  infer_instance

lemma bankKey_eq_iff {α : Type} [LinearOrder α] (p q : α × α) :
    bankKey p = bankKey q ↔ sameBank p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  constructor
  · intro h
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · exact Or.inl (by simpa [bankKey,min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using h)
    · exact Or.inr (by simpa [bankKey,min_eq_left hab,max_eq_right hab,min_eq_right hdc,max_eq_left hdc] using h)
    · exact Or.inr (by simpa [bankKey,min_eq_right hba,max_eq_left hba,min_eq_left hcd,max_eq_right hcd] using congrArg Prod.swap h)
    · exact Or.inl (by simpa [bankKey,min_eq_right hba,max_eq_left hba,min_eq_right hdc,max_eq_left hdc] using congrArg Prod.swap h)
  · rintro (h | h)
    · rw [h]
    · rw [h]
      simp [bankKey,min_comm,max_comm]

@[expose] def allQuotientBank (p : QuotientVertex G × QuotientVertex G) : Edges G :=
  univ.filter fun e => bankKey (G.quotientEnds e) = p ∧ (G.quotientEnds e).1 ≠ (G.quotientEnds e).2

@[expose] def keptLabels : Edges G :=
  univ.filter fun e => e ∈ cheapestLabels G (G.allQuotientBank (bankKey (G.quotientEnds e)))

lemma keptLabels_iff (e : E G) : e ∈ G.keptLabels ↔ (G.quotientEnds e).1 ≠ (G.quotientEnds e).2 ∧
    (univ.filter fun f => sameBank (G.quotientEnds f) (G.quotientEnds e) ∧ edgePriority G f < edgePriority G e :
      Edges G).card < 2 := by
  simp only [keptLabels,allQuotientBank,cheapestLabels,mem_filter,mem_univ,true_and,bankKey_eq_iff]
  constructor
  · rintro ⟨⟨_,hne⟩,h⟩
    refine ⟨hne,?_⟩
    convert h using 2
    ext f
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hs,hf⟩
      have hne' : (G.quotientEnds f).1 ≠ (G.quotientEnds f).2 := by
        rcases hs with h | h
        · rwa [h]
        · rw [h]
          exact Ne.symm hne
      exact ⟨⟨hs,hne'⟩,hf⟩
    · exact fun ⟨⟨hs,_⟩,hf⟩ => ⟨hs,hf⟩
  · rintro ⟨hne,h⟩
    refine ⟨⟨Or.inl rfl,hne⟩,?_⟩
    exact (card_le_card (fun f hf => by
      simp only [mem_filter,mem_univ,true_and] at hf ⊢
      exact ⟨hf.1.1,hf.2⟩)).trans_lt h

@[expose] def retainedEdge (i : Fin G.keptLabels.card) : E G :=
  G.keptLabels.orderEmbOfFin rfl i

lemma retainedEdge_injective : Function.Injective G.retainedEdge :=
  (G.keptLabels.orderEmbOfFin rfl).injective

lemma retainedEdge_mem (i : Fin G.keptLabels.card) : G.retainedEdge i ∈ G.keptLabels :=
  orderEmbOfFin_mem _ _ _

lemma retainedEdge_preimage {e : E G} (he : e ∈ G.keptLabels) : ∃ i, G.retainedEdge i = e := by
  rw [← Finset.image_orderEmbOfFin_univ G.keptLabels rfl] at he
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  exact ⟨i,hi⟩

@[expose] def positiveKeptCosts : Finset ℚ :=
  (G.keptLabels.filter fun e => 0 < G.c e).image G.c

@[expose] def canonicalScale : ℚ :=
  if h : G.positiveKeptCosts.Nonempty then 1/G.positiveKeptCosts.min' h else 1

lemma canonicalScale_pos : 0 < G.canonicalScale := by
  unfold canonicalScale
  split
  · rename_i h
    obtain ⟨e,he,heq⟩ := mem_image.mp (min'_mem G.positiveKeptCosts h)
    exact one_div_pos.mpr (heq ▸ (mem_filter.mp he).2)
  · exact zero_lt_one

lemma canonicalScale_bounded {K : ℚ} (hK : G.bounded K) {e : E G} (he : e ∈ G.keptLabels) (hp : 0 < G.c e) :
    1 ≤ G.canonicalScale * G.c e ∧ G.canonicalScale * G.c e ≤ K := by
  have hm : G.c e ∈ G.positiveKeptCosts := mem_image_of_mem _ (mem_filter.mpr ⟨he,hp⟩)
  have hN : G.positiveKeptCosts.Nonempty := ⟨G.c e,hm⟩
  obtain ⟨f,hf,hf'⟩ := mem_image.mp (min'_mem G.positiveKeptCosts hN)
  have hpos := (mem_filter.mp hf).2
  have hle := min'_le G.positiveKeptCosts _ hm
  rw [canonicalScale,dite_eq_left hN,← hf',one_div_mul_eq_div]
  exact ⟨(one_le_div hpos).mpr (hf' ▸ hle),(div_le_iff₀ hpos).mpr (hK e f hp hpos)⟩

@[expose] def canonicalGraph : Graph where
  n := G.representatives.card
  m := G.keptLabels.card
  ends := fun i => G.quotientEnds (G.retainedEdge i)
  c := fun i => G.canonicalScale * G.c (G.retainedEdge i)
  nonneg := fun i => mul_nonneg (G.canonicalScale_pos.le) (G.nonneg (G.retainedEdge i))

@[expose] def canonicalReduction : Reduction G G.canonicalGraph :=
  ⟨G.quotientVertex,G.retainedEdge,G.canonicalScale⟩

theorem canonicalReduction_valid : G.canonicalReduction.valid G := by
  classical
  let N := G.canonicalGraph
  let R := G.canonicalReduction
  refine ⟨G.quotientVertex_surjective,G.retainedEdge_injective,G.canonicalScale_pos,
    G.quotientVertex_eq_iff,fun i => ⟨rfl,((G.keptLabels_iff _).mp (G.retainedEdge_mem i)).1,rfl⟩,?_⟩
  intro e he hMissing
  let Q := G.quotientEnds e
  let key := bankKey Q
  let B := G.allQuotientBank key
  have heB : e ∈ B := mem_filter.mpr ⟨mem_univ _,rfl,he⟩
  have hNot : e ∉ cheapestLabels G B := by
    intro h
    have hk : e ∈ G.keptLabels := mem_filter.mpr ⟨mem_univ _,h⟩
    obtain ⟨i,hi⟩ := G.retainedEdge_preimage hk
    exact hMissing (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  obtain ⟨a,ha,b,hb,hab,hca,hcb⟩ := two_cheapest_before G B e heB hNot
  have hRepr (f : E G) (hf : f ∈ cheapestLabels G B) : ∃ i : E N, R.edge i = f ∧ i ∈ N.bank Q.1 Q.2 := by
    have hfB := cheapestLabels_subset G B hf
    have hfKey : bankKey (G.quotientEnds f) = key := (mem_filter.mp hfB).2.1
    have hKept : f ∈ G.keptLabels := mem_filter.mpr ⟨mem_univ _,hfKey.symm ▸ hf⟩
    obtain ⟨i,hi⟩ := G.retainedEdge_preimage hKept
    refine ⟨i,hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change sameBank (G.quotientEnds (G.retainedEdge i)) Q
    rw [hi]
    exact (bankKey_eq_iff _ _).mp hfKey
  obtain ⟨i,hi,hiB⟩ := hRepr a ha
  obtain ⟨j,hj,hjB⟩ := hRepr b hb
  exact ⟨i,j,fun h => hab (hi.symm.trans (h ▸ hj)),hiB,hjB,hi.symm ▸ hca,hj.symm ▸ hcb⟩

theorem canonicalGraph_normal (K : ℚ) (hK : G.bounded K) : G.canonicalGraph.normal K := by
  classical
  let N := G.canonicalGraph
  let R := G.canonicalReduction
  have hr := G.canonicalReduction_valid
  refine ⟨R.free_forest hr,fun e => (hr.2.2.2.2.1 e).2.1,?_,?_⟩
  · intro u v
    let key := bankKey (u,v)
    let B := cheapestLabels G (G.allQuotientBank key)
    have hSub : (N.bank u v).image R.edge ⊆ B := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hEnds : N.ends i = G.quotientEnds (R.edge i) := rfl
      have h := (mem_filter.mp hi).2
      rw [hEnds] at h
      have hKey : bankKey (G.quotientEnds (R.edge i)) = key := (bankKey_eq_iff _ _).mpr h
      have hKept : R.edge i ∈ G.keptLabels := G.retainedEdge_mem i
      have hChosen : R.edge i ∈ cheapestLabels G (G.allQuotientBank (bankKey (G.quotientEnds (R.edge i)))) :=
        (mem_filter.mp hKept).2
      rwa [hKey] at hChosen
    rw [← card_image_of_injective _ hr.2.1]
    exact (card_le_card hSub).trans (cheapestLabels_card _ _)
  · intro i hi
    have hpos : 0 < G.c (R.edge i) := by
      apply lt_of_le_of_ne (G.nonneg _)
      intro hzero
      have hFree : i ∈ N.free := by
        rw [R.free_iff_free hr]
        simp [Graph.free,hzero.symm]
      exact (mem_sdiff.mp hi).2 hFree
    exact G.canonicalScale_bounded hK (G.retainedEdge_mem i) hpos

end BoundedWeights.Graph
