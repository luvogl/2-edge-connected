module

public import Solution.Banks.BankWeights
public import Solution.Banks.LeafCharges
import all Solution.Banks.BankWeights
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Banks.QuotientConnectivity
import Solution.Graph.Connectivity
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Transfer the physical cut and pair/triple mass inequalities to the short-cycle quotient. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
open scoped Sym2
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private theorem Problem.pairMask_disjoint (p : Problem) (Y : Edges p.G) {v w s t : V p.Q}
    (hne : s(v,w) ≠ s(s,t)) : Disjoint (p.pairMask Y v w) (p.pairMask Y s t) := by
  apply disjoint_left.mpr
  intro e he hf
  exact hne ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)

private theorem pair_right_ne {V : Type} {v u w : V} (hne : u ≠ w) : s(v,u) ≠ s(v,w) := by
  intro h
  rcases Sym2.eq_iff.mp h with h | h
  · exact hne h.2
  · exact hne (h.2.trans h.1)

private theorem Problem.weighted_degree (p : Problem) (Y : Edges p.G) {S : SimpleGraph (V p.Q)}
    [DecidableRel S.Adj] (hG : p.Q.simpleMask Y = S) (hY : Y ⊆ p.X) (v : V p.Q) :
    bankDegree S (p.weight Y) v = p.G.mass p.x (p.Q.cut Y {v}) := by
  have hD : ((S.neighborFinset v : Finset (V p.Q)) : Set (V p.Q)).PairwiseDisjoint (p.pairMask Y v) := by
    intro w _ u _ hne
    exact p.pairMask_disjoint Y (pair_right_ne hne)
  have he : (S.neighborFinset v).biUnion (p.pairMask Y v) = p.Q.cut Y {v} := by
    ext e
    constructor
    · rintro he
      obtain ⟨w,hw,he⟩ := mem_biUnion.mp he
      have hN := (S.mem_neighborFinset _ _).mp hw
      obtain ⟨he,hEnds⟩ := mem_filter.mp he
      apply (p.Q.mem_cut_iff _ _ _).mpr
      refine ⟨he,?_⟩
      simp only [mem_singleton]
      change ¬ ((p.Q.ends e).1 = v ↔ (p.Q.ends e).2 = v)
      rcases (p.Q.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
        rw [h0,h1] <;> simp [hN.ne.symm]
    · intro he
      obtain ⟨he,hCross⟩ := (p.Q.mem_cut_iff _ _ _).mp he
      let a := (p.Q.ends e).1
      let b := (p.Q.ends e).2
      have hNe := p.label_ends_ne (hY he)
      have hAdj : S.Adj a b := hG ▸ p.Q.simpleMask_label_adj he hNe
      simp only [mem_singleton] at hCross
      by_cases ha : a = v
      · exact mem_biUnion.mpr ⟨b,(S.mem_neighborFinset _ _).mpr (ha ▸ hAdj),
          mem_filter.mpr ⟨he,by simp [← ha,a,b,unorderedEnds]⟩⟩
      · have hb : b = v := by
          by_contra hNo
          exact hCross (iff_of_false ha hNo)
        exact mem_biUnion.mpr ⟨a,(S.mem_neighborFinset _ _).mpr (hb ▸ hAdj.symm),
          mem_filter.mpr ⟨he,by simpa only [← hb,a,b,unorderedEnds] using Sym2.eq_swap⟩⟩
  rw [← he,bankDegree]
  exact (sum_biUnion hD).symm

private theorem Problem.weighted_degree_eq (p : Problem) (Y : Edges p.G) {S : SimpleGraph (V p.Q)}
    [DecidableRel S.Adj] (hG : p.Q.simpleMask Y = S) (hY : Y ⊆ p.X)
    {v : V p.Q} (hv : v ∈ p.roots) :
    bankDegree S (p.weight Y) v = 2+2*p.slack v-p.deficit Y v := by
  rw [p.weighted_degree Y hG hY]
  have hCut : p.Q.cut Y {v} = p.G.cut Y (p.G.component p.F v) := by
    have hh := p.G.componentGraph_cut_singleton p.F Y v
    simpa only [p.root_fixed hv] using hh
  rw [hCut]
  simp only [Problem.slack,Problem.deficit,hv,ite_true,bankDeficit]
  ring

private theorem Problem.pair_supported (p : Problem) {Y : Edges p.G}
    (hY : Y ⊆ p.data.complementary) {v w : V p.Q} {T : Shore p.Q}
    (hv : v ∈ T) (hw : w ∈ T) :
    p.pairMask Y v w ⊆ p.G.internal p.data.complementary ((T.image (p.G.component p.F)).biUnion id) := by
  intro e he
  obtain ⟨he,hEnds⟩ := mem_filter.mp he
  have hInside (z : V p.G) (t : V p.Q) (ht : t ∈ T) (hRoot : p.G.componentRoot p.F z = t) :
      z ∈ (T.image (p.G.component p.F)).biUnion id :=
    mem_biUnion.mpr ⟨_,mem_image_of_mem _ ht,by
      have hz := p.G.joined_symm (p.G.joined_componentRoot p.F z)
      exact (p.G.mem_component_iff _ _ _).mpr (hRoot ▸ hz)⟩
  refine mem_filter.mpr ⟨hY he,?_⟩
  rcases (p.Q.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨hInside _ _ hv h0,hInside _ _ hw h1⟩
  · exact ⟨hInside _ _ hw h0,hInside _ _ hv h1⟩

private theorem Problem.pair_bound (p : Problem) (Y : Edges p.G)
    (hY : Y ⊆ p.data.complementary) {v w : V p.Q}
    (hv : v ∈ p.roots) (hw : w ∈ p.roots) (hn : v ≠ w) :
    p.weight Y v w ≤ 1 + p.slack v + p.slack w := by
  let T : Shore p.Q := {v,w}
  let B := T.image (p.G.component p.F)
  have hS : T ⊆ p.roots := insert_subset hv (singleton_subset_iff.mpr hw)
  have hInj := p.child_roots_injective.mono hS
  have hCard : B.card = 2 := (card_image_of_injOn hInj).trans (card_pair hn)
  have hB : B ⊆ p.children := by rw [← p.child_roots_image]; exact image_mono _ hS
  have hMass := (pair_triple_bounds p.G p.F p.X p.R p.C p.U p.x p.valid).2 B hB (Or.inl hCard)
  have hLe : p.weight Y v w ≤ p.G.mass p.x (p.G.internal p.data.complementary (B.biUnion id)) :=
    sum_le_sum_of_subset_of_nonneg (p.pair_supported hY (mem_insert_self v {w})
      (mem_insert_of_mem (mem_singleton_self w))) (fun e _ _ => p.nonneg e)
  have hSum : (∑ D ∈ B, p.G.childSlack p.x D) = p.slack v + p.slack w := by
    rw [show B = T.image (p.G.component p.F) from rfl,sum_image hInj]
    simp only [T,sum_pair hn,Problem.slack,hv,hw,ite_true]
  change p.G.mass p.x (p.G.internal p.data.complementary (B.biUnion id)) ≤ _ at hMass
  rw [hCard,Nat.cast_ofNat,hSum] at hMass
  linarith only [hLe,hMass]

private theorem Problem.triple_bound (p : Problem) (Y : Edges p.G)
    (hY : Y ⊆ p.data.complementary) {a b c : V p.Q}
    (ha : a ∈ p.roots) (hb : b ∈ p.roots) (hc : c ∈ p.roots)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    p.weight Y a b + p.weight Y b c + p.weight Y c a ≤
      2 + p.slack a + p.slack b + p.slack c := by
  let T : Shore p.Q := {a,b,c}
  let B := T.image (p.G.component p.F)
  have hS : T ⊆ p.roots := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hInj := p.child_roots_injective.mono hS
  have hNot : a ∉ ({b,c} : Shore p.Q) := by simp [hab,hca.symm]
  have hCard : B.card = 3 := by
    rw [show B = T.image (p.G.component p.F) from rfl,card_image_of_injOn hInj]
    simp [T,card_insert_of_notMem hNot,card_pair hbc]
  have hB : B ⊆ p.children := by rw [← p.child_roots_image]; exact image_mono _ hS
  have hMass := (pair_triple_bounds p.G p.F p.X p.R p.C p.U p.x p.valid).2 B hB (Or.inr hCard)
  let A₁ := p.pairMask Y a b
  let A₂ := p.pairMask Y b c
  let A₃ := p.pairMask Y c a
  have hA₁ : a ∈ T := mem_insert_self _ _
  have hA₂ : b ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hA₃ : c ∈ T := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have h12 : Disjoint A₁ A₂ := p.pairMask_disjoint Y (by simp [hab,hca.symm,hbc])
  have h13 : Disjoint A₁ A₃ := p.pairMask_disjoint Y (by simp [hca.symm,hbc])
  have h23 : Disjoint A₂ A₃ := p.pairMask_disjoint Y (by simp [hab.symm,hbc])
  have h12_3 : Disjoint (A₁ ∪ A₂) A₃ := disjoint_union_left.mpr ⟨h13,h23⟩
  have hMassUnion : p.G.mass p.x ((A₁ ∪ A₂) ∪ A₃) ≤ p.G.mass p.x (p.G.internal p.data.complementary (B.biUnion id)) :=
    sum_le_sum_of_subset_of_nonneg
      (union_subset (union_subset (p.pair_supported hY hA₁ hA₂) (p.pair_supported hY hA₂ hA₃))
        (p.pair_supported hY hA₃ hA₁)) (fun e _ _ => p.nonneg e)
  have hSum : (∑ D ∈ B, p.G.childSlack p.x D) = p.slack a + (p.slack b + p.slack c) := by
    rw [show B = T.image (p.G.component p.F) from rfl,sum_image hInj]
    simp only [T,sum_insert hNot,sum_pair hbc,Problem.slack,ha,hb,hc,ite_true]
  unfold mass at hMassUnion
  rw [sum_union h12_3,sum_union h12] at hMassUnion
  change p.weight Y a b + p.weight Y b c + p.weight Y c a ≤
    p.G.mass p.x (p.G.internal p.data.complementary (B.biUnion id)) at hMassUnion
  change p.G.mass p.x (p.G.internal p.data.complementary (B.biUnion id)) ≤ _ at hMass
  rw [hCard,Nat.cast_ofNat,hSum] at hMass
  linarith only [hMassUnion,hMass]

private theorem Problem.residual_leaves_bound (p : Problem) (S : Shore p.Q) :
    let Y := p.Q.induceEdges p.data.complementary S
    let A := p.Q.induceEdges p.data.leaders S
    ((leafBlocks (p.Q.simpleMask A)).card : ℝ) ≤
      2 * ((∑ v, p.slack v) + ∑ v, p.deficit Y v) := by
  dsimp only
  let Y := p.Q.induceEdges p.data.complementary S
  let A := p.Q.induceEdges p.data.leaders S
  let D := p.Q.simpleMask A
  have hY : Y ⊆ p.data.complementary := filter_subset _ _
  have hG := p.retained_complementary_graph S
  have hRoots (a b : V p.Q) (h : D.Adj a b) : a ∈ p.roots ∧ b ∈ p.roots := by
    obtain ⟨_,e,he,hEnds⟩ := h
    have hC := p.candidate_ends (p.data.leader_candidate (mem_filter.mp he).1)
    rcases (p.Q.simpleMask_ends_iff _ _ _).mp hEnds with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact ⟨h0 ▸ hC.1,h1 ▸ hC.2⟩
    · exact ⟨h1 ▸ hC.2,h0 ▸ hC.1⟩
  refine leaf_blocks_bound D (p.weight Y) p.slack (p.deficit Y) (fun u v _ => p.weight_nonneg Y u v)
    (p.weight_symm Y) p.slack_nonneg (p.deficit_nonneg Y) (fun v hv => ?_) (fun a b hab => ?_)
    (fun a b c hab hbc hca => ?_)
  · obtain ⟨u,hu⟩ := hv
    exact p.weighted_degree_eq Y hG (hY.trans p.complementary_candidates) (hRoots v u ((D.mem_neighborFinset _ _).mp hu)).1
  · exact p.pair_bound Y hY (hRoots a b hab).1 (hRoots a b hab).2 hab.ne
  · exact p.triple_bound Y hY (hRoots a b hab).1 (hRoots a b hab).2 (hRoots b c hbc).2 hab.ne hbc.ne hca.ne

end WeightedECSS.Bank
