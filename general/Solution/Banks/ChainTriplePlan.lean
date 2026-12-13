module

public import Solution.Banks.PathPurchaseData
import all Solution.Banks.PathPurchaseData
import all Solution.Banks.PathConnectors
import all Solution.Banks.BankWeights
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.ResidualBudget
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Mathlib.Tactic

/-! Choose witnesses for disjoint triples and account for every spanned bank. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def ChainPurchaseInput.rank (c : ChainPurchaseInput) (v : V c.p.Q) : ℕ :=
  c.p.Q.bankPathRank c.chains.paths v

private def ChainPurchaseInput.walkRanks (c : ChainPurchaseInput) : List ℕ :=
  (List.finRange c.p.Q.n).map c.rank

private def ChainPurchaseInput.centers (c : ChainPurchaseInput) : Finset ℕ :=
  c.walkRanks.foldl (addTriple c.available) ∅

private theorem ChainPurchaseInput.center_subset (c : ChainPurchaseInput) : c.centers ⊆ c.available :=
  (greedy_triples_spec c.available c.walkRanks ∅ (empty_subset _) (by simp)).2.1

private theorem ChainPurchaseInput.centers_separated (c : ChainPurchaseInput) :
    (c.centers : Set ℕ).Pairwise fun s t => ¬ nearTriple s t :=
  (greedy_triples_spec c.available c.walkRanks ∅ (empty_subset _) (by simp)).2.2.1

private theorem ChainPurchaseInput.available_vertex (c : ChainPurchaseInput) {t : ℕ} (ht : t ∈ c.available) :
    ∃ v : V c.p.Q, c.rank v = t := by
  obtain ⟨e,he,ht⟩ := mem_biUnion.mp ht
  have hh := mem_Ioo.mp ht
  have heX := (mem_filter.mp he).1
  have heJ := (mem_filter.mp he).2
  obtain ⟨v,_,hv⟩ := c.p.Q.chain_vertex_at_rank c.chains.paths heJ (c.p.label_ends_ne heX) hh.1.le hh.2.le
  exact ⟨v,hv⟩

private theorem ChainPurchaseInput.centers_cover (c : ChainPurchaseInput) :
    ∀ t ∈ c.available, ∃ s ∈ c.centers, nearTriple s t := by
  intro t ht
  obtain ⟨v,hv⟩ := c.available_vertex ht
  have hMem : t ∈ c.walkRanks := List.mem_map.mpr ⟨v,List.mem_finRange v,hv⟩
  exact (greedy_triples_spec c.available c.walkRanks ∅ (empty_subset _) (by simp)).2.2.2 t hMem ht

private def ChainPurchaseInput.witnessMask (c : ChainPurchaseInput) (s : ℕ) : Edges c.p.G :=
  c.intrachain.filter fun e => c.lo e < s ∧ s < c.hi e

private theorem ChainPurchaseInput.witnessMask_nonempty (c : ChainPurchaseInput) {s : ℕ} (hs : s ∈ c.available) :
    (c.witnessMask s).Nonempty := by
  obtain ⟨e,he,hs⟩ := mem_biUnion.mp hs
  exact ⟨e,mem_filter.mpr ⟨he,mem_Ioo.mp hs⟩⟩

private def ChainPurchaseInput.witness (c : ChainPurchaseInput) (s : {s // s ∈ c.centers}) : E c.p.G :=
  (c.witnessMask s.val).min' (c.witnessMask_nonempty (c.center_subset s.property))

private theorem ChainPurchaseInput.witness_valid (c : ChainPurchaseInput) (s : {s // s ∈ c.centers}) :
    c.witness s ∈ c.intrachain ∧ c.lo (c.witness s) < s.val ∧ s.val < c.hi (c.witness s) :=
  mem_filter.mp (min'_mem _ _)

private def ChainPurchaseInput.witnesses (c : ChainPurchaseInput) : Edges c.p.G :=
  c.centers.attach.image c.witness

private theorem ChainPurchaseInput.witnesses_bound (c : ChainPurchaseInput) : c.witnesses.card ≤ c.centers.card :=
  card_image_le.trans_eq card_attach

private theorem ChainPurchaseInput.witnesses_intrachain (c : ChainPurchaseInput) : c.witnesses ⊆ c.intrachain := by
  intro e he
  obtain ⟨s,_,rfl⟩ := mem_image.mp he
  exact (c.witness_valid s).1

private def ChainPurchaseInput.endBanks (c : ChainPurchaseInput) : Edges c.p.Q :=
  c.banks.filter fun e => c.p.Q.degree c.banks (c.p.Q.ends e).1 ≤ 1 ∨ c.p.Q.degree c.banks (c.p.Q.ends e).2 ≤ 1

private def ChainPurchaseInput.position (c : ChainPurchaseInput) (e : E c.p.Q) : ℕ :=
  c.p.Q.bankPathPosition c.chains.paths e

private def ChainPurchaseInput.savedBanks (c : ChainPurchaseInput) : Edges c.p.Q :=
  c.banks.filter fun e => c.position e ∈ c.centers.biUnion tripleBoundary

private def ChainPurchaseInput.firstDoubles (c : ChainPurchaseInput) : Edges c.p.Q :=
  (c.banks \ c.savedBanks) ∪ c.endBanks

private def ChainPurchaseInput.spanDoubles (c : ChainPurchaseInput) : Edges c.p.Q :=
  c.banks.filter fun e => c.position e ∈ spannedBanks c.lo c.hi c.intrachain

private def ChainPurchaseInput.highBanks (c : ChainPurchaseInput) : Edges c.p.Q :=
  c.banks.filter fun e => (c.p.data.input.ratio : ℝ) < c.p.slack (c.p.Q.ends e).1 ∨
    (c.p.data.input.ratio : ℝ) < c.p.slack (c.p.Q.ends e).2

private def ChainPurchaseInput.secondDoubles (c : ChainPurchaseInput) : Edges c.p.Q :=
  (c.spanDoubles ∪ c.endBanks) ∪ c.highBanks

private theorem ChainPurchaseInput.firstDoubles_subset (c : ChainPurchaseInput) : c.firstDoubles ⊆ c.banks :=
  union_subset sdiff_subset (filter_subset _ _)

private theorem ChainPurchaseInput.secondDoubles_subset (c : ChainPurchaseInput) : c.secondDoubles ⊆ c.banks :=
  union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)

private theorem ChainPurchaseInput.boundary_positions (c : ChainPurchaseInput) (s : {s // s ∈ c.centers}) :
    ∀ t ∈ tripleBoundary s.val, ∃ e ∈ c.banks, c.position e = t := by
  intro t ht
  have hw := c.witness_valid s
  have hwX := (mem_filter.mp hw.1).1
  have hwJ := (mem_filter.mp hw.1).2
  rw [tripleBoundary,mem_insert,mem_singleton] at ht
  have hLow : c.lo (c.witness s) < t := by omega
  have hHigh : t ≤ c.hi (c.witness s) := by omega
  obtain ⟨e,he,hPos⟩ := c.p.Q.chain_bank_at_position c.chains.paths hwJ (c.p.label_ends_ne hwX) hLow hHigh
  exact ⟨e,c.p.Q.path_subset _ _ _ he,hPos⟩

private theorem ChainPurchaseInput.savedBanks_count (c : ChainPurchaseInput) : c.savedBanks.card = 2*c.centers.card := by
  have hImage : c.savedBanks.image c.position = c.centers.biUnion tripleBoundary := by
    ext t
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp he).2
    · rintro h
      obtain ⟨s,hs,ht⟩ := mem_biUnion.mp h
      obtain ⟨e,he,hPos⟩ := c.boundary_positions ⟨s,hs⟩ t ht
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hPos.symm ▸ h⟩,hPos⟩
  have hSub : c.savedBanks ⊆ c.banks := filter_subset _ _
  have hInj : Set.InjOn c.position (c.savedBanks : Set (E c.p.Q)) :=
    (c.p.Q.bank_path_position_injective c.chains.paths).mono hSub
  rw [← card_image_of_injOn hInj,hImage,boundary_card c.centers c.centers_separated]

private theorem ChainPurchaseInput.spanDoubles_count (c : ChainPurchaseInput) : c.spanDoubles.card ≤ 6*c.centers.card := by
  have hSub : c.spanDoubles ⊆ c.banks := filter_subset _ _
  have hCard := card_le_card_of_injOn
    (s := c.spanDoubles) (t := spannedBanks c.lo c.hi c.intrachain) c.position
    (fun e he => (mem_filter.mp he).2)
    ((c.p.Q.bank_path_position_injective c.chains.paths).mono hSub)
  exact hCard.trans (spanned_bank_count c.lo c.hi c.intrachain c.centers c.centers_cover)

end WeightedECSS.Bank
