module

public import Solution.Banks.OptionSemantics
public import Solution.Banks.DeficitCounts
import all Solution.Banks.OptionSemantics
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.QuotientConnectivity
import Solution.Graph.ComponentEdges
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Assign the full fractional mass of each physical bank to its quotient adjacency. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private structure Problem where
  data : Data
  valid : data.input.G.bankInstance data.input.F data.input.X data.input.R data.input.C data.input.U
    (realPoint data.input.x)

private abbrev Problem.G (p : Problem) := p.data.input.G
private abbrev Problem.F (p : Problem) := p.data.input.F
private abbrev Problem.X (p : Problem) := p.data.input.X
private abbrev Problem.R (p : Problem) := p.data.input.R
private abbrev Problem.C (p : Problem) := p.data.input.C
private abbrev Problem.U (p : Problem) := p.data.input.U
private abbrev Problem.Q (p : Problem) := p.data.quotient
private abbrev Problem.x (p : Problem) := realPoint p.data.input.x

private def Problem.children (p : Problem) : Finset (Shore p.G) := p.G.bankChildren p.F p.C
private def Problem.roots (p : Problem) : Shore p.Q := p.C.image (p.G.componentRoot p.F)
private def Problem.slack (p : Problem) (v : V p.Q) : ℝ :=
  if v ∈ p.roots then p.G.childSlack p.x (p.G.component p.F v) else 0
private def Problem.deficit (p : Problem) (Y : Edges p.G) (v : V p.Q) : ℝ :=
  if v ∈ p.roots then p.G.bankDeficit Y p.x (p.G.component p.F v) else 0

private theorem Problem.nonneg (p : Problem) (e : E p.G) : 0 ≤ p.x e := p.valid.2.2.2.2.2.2.2.2.2.2.1 e

private theorem Problem.cut_mass (p : Problem) (D : Shore p.G) (hD : p.G.proper D) :
    2 ≤ p.G.mass p.x (p.G.cut univ D) :=
  p.valid.2.2.2.2.2.2.2.2.2.2.2 D hD

private theorem Problem.eligible_children (p : Problem) : p.U ⊆ p.children := p.valid.2.2.2.2.2.2.2.2.1

private theorem Problem.child_mem_of_mem_scope (p : Problem) {v : V p.G} (hv : v ∈ p.C) :
    p.G.component p.F v ∈ p.children := by
  apply (p.G.mem_biUnion_components_iff (filter_subset _ _) v).mp
  exact p.valid.2.1.symm ▸ hv

private theorem Problem.root_child (p : Problem) {v : V p.Q} (hv : v ∈ p.roots) :
    p.G.component p.F v ∈ p.children := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  rw [← (p.G.component_eq_iff _ _ _).mpr (p.G.joined_componentRoot p.F u)]
  exact p.child_mem_of_mem_scope hu

private theorem Problem.root_fixed (p : Problem) {v : V p.Q} (hv : v ∈ p.roots) :
    p.G.componentRoot p.F v = v := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hv
  exact ((p.G.componentRoot_eq_iff _ _ _).mpr (p.G.joined_componentRoot p.F u)).symm

private theorem Problem.child_roots_injective (p : Problem) :
    Set.InjOn (p.G.component p.F) (p.roots : Set (V p.G)) := by
  intro u hu v hv h
  have hh := (p.G.componentRoot_eq_iff _ _ _).mpr ((p.G.component_eq_iff _ _ _).mp h)
  rwa [p.root_fixed hu,p.root_fixed hv] at hh

private theorem Problem.child_roots_image (p : Problem) :
    p.roots.image (p.G.component p.F) = p.children := by
  ext D
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact p.root_child hv
  · obtain ⟨hD,hC⟩ := mem_filter.mp h
    obtain ⟨v,hv⟩ := p.G.components_nonempty p.F hD
    refine mem_image.mpr ⟨p.G.componentRoot p.F v,mem_image_of_mem _ (hC hv),?_⟩
    exact p.G.component_eq_of_mem hD (p.G.component_eq_of_mem hD hv ▸ p.G.componentRoot_mem p.F v)

private theorem Problem.roots_card (p : Problem) : p.roots.card = p.children.card := by
  rw [← p.child_roots_image,card_image_of_injOn p.child_roots_injective]

private theorem Problem.sum_roots (p : Problem) (f : Shore p.G → ℝ) :
    (∑ v ∈ p.roots, f (p.G.component p.F v)) = ∑ D ∈ p.children, f D := by
  rw [← p.child_roots_image,sum_image p.child_roots_injective]

private theorem Problem.children_proper (p : Problem) {D : Shore p.G} (hD : D ∈ p.children) : p.G.proper D := by
  have hC : 4 ≤ p.children.card := p.valid.2.2.1
  have hN : 1 < p.children.card := by omega
  obtain ⟨W,hW,hne⟩ := exists_mem_ne hN D
  refine ⟨p.G.components_nonempty p.F (mem_filter.mp hD).1,?_⟩
  intro hAll
  obtain ⟨v,hv⟩ := p.G.components_nonempty p.F (mem_filter.mp hW).1
  exact disjoint_left.mp (p.G.components_disjoint p.F W (mem_filter.mp hW).1 D (mem_filter.mp hD).1 hne)
    hv (hAll ▸ mem_univ v)

private theorem Problem.slack_nonneg (p : Problem) (v : V p.Q) : 0 ≤ p.slack v := by
  by_cases hv : v ∈ p.roots
  · have hh := p.cut_mass _ (p.children_proper (p.root_child hv))
    simp only [Problem.slack,hv,ite_true,childSlack]
    linarith
  · simp [Problem.slack,hv]

private theorem Problem.deficit_nonneg (p : Problem) (Y : Edges p.G) (v : V p.Q) : 0 ≤ p.deficit Y v := by
  by_cases hv : v ∈ p.roots
  · simpa only [Problem.deficit,hv,ite_true] using p.G.bankDeficit_nonneg Y p.x p.nonneg (p.G.component p.F v)
  · simp [Problem.deficit,hv]

private theorem Problem.sum_slack (p : Problem) : (∑ v, p.slack v) = ∑ D ∈ p.children, p.G.childSlack p.x D := by
  simp only [Problem.slack,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  exact p.sum_roots _

private theorem Problem.sum_deficit (p : Problem) (Y : Edges p.G) :
    (∑ v, p.deficit Y v) = ∑ D ∈ p.children, p.G.bankDeficit Y p.x D := by
  simp only [Problem.deficit,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  exact p.sum_roots _

private theorem Problem.candidate_ends (p : Problem) {e : E p.G} (he : e ∈ p.X) :
    (p.Q.ends e).1 ∈ p.roots ∧ (p.Q.ends e).2 ∈ p.roots := by
  have h := mem_filter.mp (p.valid.2.2.2.2.1 he)
  exact ⟨mem_image_of_mem _ h.2.1,mem_image_of_mem _ h.2.2⟩

private theorem Problem.label_ends_ne (p : Problem) {e : E p.G} (he : e ∈ p.X) :
    (p.Q.ends e).1 ≠ (p.Q.ends e).2 := p.data.quotient_candidate_loopless he

private theorem Problem.complementary_candidates (p : Problem) : p.data.complementary ⊆ p.X := by
  intro e he
  exact (mem_filter.mp ((complementary_iff ⟨p.data,e⟩).mp he).1).1

private def Problem.pairMask (p : Problem) (Y : Edges p.G) (v w : V p.Q) : Edges p.G :=
  Y.filter fun e => p.Q.unorderedEnds e = s(v,w)

private def Problem.weight (p : Problem) (Y : Edges p.G) (v w : V p.Q) : ℝ :=
  p.G.mass p.x (p.pairMask Y v w)

private theorem Problem.weight_symm (p : Problem) (Y : Edges p.G) (v w : V p.Q) :
    p.weight Y v w = p.weight Y w v := by
  unfold weight pairMask
  rw [Sym2.eq_swap (a := v) (b := w)]

private theorem Problem.weight_nonneg (p : Problem) (Y : Edges p.G) (v w : V p.Q) :
    0 ≤ p.weight Y v w := sum_nonneg fun e _ => p.nonneg e

private theorem Problem.retained_complementary_graph (p : Problem) (S : Shore p.Q) :
    p.Q.simpleMask (p.Q.induceEdges p.data.complementary S) =
      p.Q.simpleMask (p.Q.induceEdges p.data.leaders S) := by
  ext v w
  constructor
  · rintro ⟨hn,e,he,hEnds⟩
    have hm := mem_filter.mp he
    obtain ⟨f,hf,hBank⟩ := complementary_has_leader p.data (fun D hD => (mem_filter.mp (p.eligible_children hD)).1) hm.1
    have hEq := p.data.same_bank_quotient_ends (p.complementary_candidates hm.1) (p.data.leader_candidate hf) hBank
    have hF : f ∈ p.Q.induceEdges p.data.leaders S := by
      apply mem_filter.mpr
      refine ⟨hf,?_⟩
      rcases (p.Q.simpleMask_ends_iff _ _ _).mp hEq with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact ⟨hl ▸ hm.2.1,hr ▸ hm.2.2⟩
      · exact ⟨hr ▸ hm.2.2,hl ▸ hm.2.1⟩
    exact ⟨hn,f,hF,hEq.symm.trans hEnds⟩
  · rintro ⟨hn,e,he,hEnds⟩
    obtain ⟨he,hL,hR⟩ := mem_filter.mp he
    exact ⟨hn,e,mem_filter.mpr ⟨leader_complementary p.data he,hL,hR⟩,hEnds⟩

end WeightedECSS.Bank
