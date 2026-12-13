module

public import Solution.Banks.CycleCertificateData
public import Solution.Banks.SeamEncoding
public import Solution.Banks.DoublingEncoding
public import Solution.Banks.PathConnectorEncoding
import all Solution.Banks.CycleCertificateData
import all Solution.Banks.CyclePurchaseCore
import all Solution.Banks.CycleSeams
import all Solution.Banks.SeamEncoding
import all Solution.Banks.SeedEncoding
import all Solution.Banks.DoublingEncoding
import all Solution.Banks.Doubling
import all Solution.Banks.PathConnectorEncoding
import all Solution.Banks.PathConnectors
import all Solution.Banks.BankScope
import all Solution.Banks.BankWeights
import all Solution.Banks.BankLeaders
import all Solution.Banks.QuotientEncoding
import all Solution.Banks.ComplementaryLabels
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import all Solution.Banks.ResidualBudget
import all Solution.Graph.ShoreGraph
import Solution.Graph.ContractionEncoding
import Solution.Graph.ForestScanMachine
import Solution.Machines.Composition
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Materialize the completed cycles, then add a mixed certificate in their quotient. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def CyclePurchaseInput.word (c : CyclePurchaseInput) : Word :=
  frameWord c.p.data.labelWord (frameWord (graphWord c.p.Q) (setWord c.cycleLabels))

private def cycleSeamQuery : WordQuery CyclePurchaseInput.word (fun c => setWord c.seams) :=
  (WordQuery.id CyclePurchaseInput.word).right.pipe (seamsQuery.reindex fun c : CyclePurchaseInput =>
    ⟨c.p.Q,c.cycleLabels⟩)

private def difference {D : Type} {input : D → Word} {n : D → ℕ}
    {L R : (d : D) → Finset (Fin (n d))}
    (left : WordQuery input (fun d => setWord (L d))) (right : WordQuery input (fun d => setWord (R d))) :
    WordQuery input (fun d => setWord (L d \ R d)) :=
  (left.pair right).mapOutput (Machine.zipMasks (fun a b => a && !b)) fun d => by
    have h := Machine.runs_zipMasks (fun a b => a && !b) (setWord (L d)) (setWord (R d)) (by simp [setWord])
    rwa [zipMasks_setWord (fun a b => a && !b) _ _ (L d \ R d)
      (fun e => by simp only [mem_sdiff,decide_not,Bool.decide_and])] at h

private def mergeMasks {D : Type} {input : D → Word} {n : D → ℕ}
    {L R : (d : D) → Finset (Fin (n d))}
    (left : WordQuery input (fun d => setWord (L d))) (right : WordQuery input (fun d => setWord (R d))) :
    WordQuery input (fun d => setWord (L d ∪ R d)) :=
  (left.pair right).mapOutput (Machine.zipMasks (· || ·)) fun d => by
    have h := Machine.runs_zipMasks (· || ·) (setWord (L d)) (setWord (R d)) (by simp [setWord])
    rwa [zipMasks_setWord (· || ·) _ _ (L d ∪ R d)
      (fun e => by simp only [mem_union,Bool.decide_or])] at h

private def openCycleQuery : WordQuery CyclePurchaseInput.word (fun c => setWord c.openLabels) :=
  difference (WordQuery.id CyclePurchaseInput.word).right.right cycleSeamQuery

private def cycleForestQuery : WordQuery CyclePurchaseInput.word (fun c => setWord c.forest) :=
  let raw := WordQuery.id CyclePurchaseInput.word
  let leaders := raw.left.pipe (leaderMask.reindex fun c : CyclePurchaseInput => c.p.data)
  (raw.right.left.pair (leaders.pair openCycleQuery)).mapOutput Machine.forestScan
    (fun c => Machine.runs_forestScan c.p.Q c.p.data.leaders c.openLabels)

private def cycleExtraQuery : WordQuery CyclePurchaseInput.word (fun c => setWord c.doubled) :=
  mergeMasks cycleSeamQuery (difference cycleForestQuery openCycleQuery)

private def cycleConnectorQuery : WordQuery CyclePurchaseInput.word (fun c => setWord c.chains.connectors) :=
  let prep := (WordQuery.id CyclePurchaseInput.word).left.pair openCycleQuery
  prep.pipe ((preparePathChoices.pipe connectorsQuery).reindex CyclePurchaseInput.chains)

private def cycleDoubleQuery : WordQuery CyclePurchaseInput.word (fun c => setWord (c.p.data.doubleBanks c.doubled)) :=
  let prep := (WordQuery.id CyclePurchaseInput.word).left.pair cycleExtraQuery
  prep.pipe (doubleBanksQuery.reindex fun c : CyclePurchaseInput => ⟨c.p.data,c.doubled,c.doubled_leaders⟩)

private def cycleCoreQuery : WordQuery CyclePurchaseInput.word (fun c => setWord c.core) :=
  mergeMasks cycleConnectorQuery cycleDoubleQuery

private def cycleCertificateWord (c : CyclePurchaseInput) : Word :=
  frameWord c.p.data.word (setWord c.core)

private def cycleOnScope : WordQuery cycleCertificateWord (fun c => graphWord c.scopedGraph) :=
  let parsed := (WordQuery.id cycleCertificateWord).left.left
  (parsed.left.pair parsed.right.right.right.right.right.right.left).mapOutput Machine.shoreGraphWord
    (fun c => Machine.runs_shoreGraphWord c.p.G c.p.C (card_pos.mpr c.p.scope_nonempty))

private def scopedOldQuery : WordQuery cycleCertificateWord (fun c => setWord c.scopedOld) :=
  let parsed := (WordQuery.id cycleCertificateWord).left.left
  let F := parsed.right.right.right.left
  let scope := parsed.right.right.right.right.right.right.left
  (parsed.left.pair (F.pair scope)).mapOutput Machine.induceEdgeMask
    (fun c => Machine.runs_induceEdgeMask c.p.G c.p.F c.p.C)

private def collapsedCycleQuery : WordQuery cycleCertificateWord (fun c => graphWord c.certGraph) :=
  let installed := mergeMasks scopedOldQuery (WordQuery.id cycleCertificateWord).right
  (cycleOnScope.pair installed).mapOutput Machine.collapseMarkedEdges
    (fun c => Machine.runs_collapseMarkedEdges c.scopedGraph c.scopedInstalled)

private def cycleCertForestQuery : WordQuery cycleCertificateWord (fun c => setWord c.certForest) :=
  let parsed := (WordQuery.id cycleCertificateWord).left.left
  let R := parsed.right.right.right.right.right.left
  let split : WordQuery cycleCertificateWord (fun c => setWord c.splitOld) := difference scopedOldQuery R
  let zero := R.mapOutput (output := fun c => setWord (∅ : Edges c.p.G))
    (Machine.mapWord (fun _ => [false]) []) fun c => by
    simpa only [List.append_nil,← List.map_eq_flatMap,List.map_const',setWord,List.length_ofFn,
      notMem_empty,decide_false,List.ofFn_const] using Machine.runs_mapWord (fun _ => [false]) [] (setWord c.p.R)
  (collapsedCycleQuery.pair (zero.pair split)).mapOutput Machine.componentCandidates
    (fun c => Machine.runs_componentCandidates c.certGraph ∅ c.splitOld)

private def cycleCertCandidatesQuery : WordQuery cycleCertificateWord (fun c => setWord c.certCandidates) :=
  let X := (WordQuery.id cycleCertificateWord).left.left.right.right.right.right.left
  (collapsedCycleQuery.pair (cycleCertForestQuery.pair X)).mapOutput Machine.componentCandidates
    (fun c => Machine.runs_componentCandidates c.certGraph c.certForest c.p.X)

private def cycleMixedInput : WordQuery cycleCertificateWord (fun c =>
    graphWord c.certGraph ++ setWord c.certForest ++ setWord c.certCandidates ++ familyWord (∅ : Finset (Shore c.certGraph))) :=
  let empty := (WordQuery.const cycleCertificateWord (natWord 0)).castOutput
    (right := fun c => familyWord (∅ : Finset (Shore c.certGraph))) (fun c => by simp [familyWord,listWord])
  ((collapsedCycleQuery.append cycleCertForestQuery).append cycleCertCandidatesQuery).append empty

private theorem cycle_certificate : ∃ M : Machine, ∀ c : CyclePurchaseInput, ∃ B ⊆ c.p.X,
    M.runs (cycleCertificateWord c) (setWord B) ∧ (B.card : ℝ) ≤ 4*c.p.error ∧
    ∀ e ∈ c.p.X \ (c.core ∪ B), c.p.G.protectedLabel (c.installed ∪ B) e := by
  obtain ⟨M,hM⟩ := mixed_certificate
  refine ⟨cycleMixedInput.machine.compose M,?_⟩
  intro c
  have hBetween : c.certGraph.betweenChildren c.certForest c.certCandidates := fun e he => (mem_filter.mp he).2
  obtain ⟨B,hB,hRun,hCost,hProtect⟩ := hM c.certGraph c.certForest c.certCandidates ∅ c.cert_paths hBetween
    (empty_subset _) (by simp)
  have hB' : B ⊆ c.p.X := hB.trans (filter_subset _ _)
  have hSize : (B.card : ℝ) ≤ 4*((c.certGraph.components c.certForest).card : ℝ) := by
    simp only [card_empty,Nat.mul_zero,zero_add,sdiff_empty] at hCost
    exact_mod_cast hCost
  refine ⟨B,hB',Machine.runs_compose _ _ _ _ _ (cycleMixedInput.runs c) hRun,
    hSize.trans (mul_le_mul_of_nonneg_left c.cert_component_bound (by norm_num)),?_⟩
  intro e he
  obtain ⟨heX,heNot⟩ := mem_sdiff.mp he
  by_cases heC : e ∈ c.certCandidates
  · have heB : e ∈ c.certCandidates \ B := mem_sdiff.mpr ⟨heC,fun h => heNot (mem_union_right _ h)⟩
    have hScope : c.scopedInstalled ∪ B ⊆ c.p.G.internal univ c.p.C :=
      union_subset c.scoped_installed_supported (hB'.trans c.p.valid.2.2.2.2.1)
    have hSub : c.certForest ∪ B ⊆ c.scopedInstalled ∪ B := by
      exact union_subset_union ((filter_subset _ _).trans (sdiff_subset.trans subset_union_left)) Subset.rfl
    have h := c.scopedGraph.collapsedGraph_robust_lift c.scopedInstalled (c.certForest ∪ B) (hProtect e heB)
    have h' := c.scopedGraph.robust_mono
      (union_subset (subset_union_left : c.scopedInstalled ⊆ c.scopedInstalled ∪ B) hSub) h
    obtain ⟨hu,hv⟩ := c.p.G.supports_ends c.p.valid.2.2.2.2.1 heX
    have hG := (c.p.G.shoreGraph_robust c.p.C _ hScope hu hv).mp h'
    have hInc : c.scopedInstalled ∪ B ⊆ c.installed ∪ B := by
      rw [c.core_internal]
      exact union_subset_union (filter_subset _ _) Subset.rfl
    exact c.p.G.robust_mono hInc hG
  · exact c.p.G.robust_mono subset_union_left (c.uncertified_absorbed heX heC)

private def cycleCoreWire : WordQuery CyclePurchaseInput.word cycleCertificateWord :=
  (WordQuery.id CyclePurchaseInput.word).left.left.pair cycleCoreQuery

private theorem cycle_purchase : ∃ M : Machine, ∀ c : CyclePurchaseInput, ∃ H ⊆ c.p.X,
    M.runs c.word (setWord H) ∧
      (H.card : ℝ) ≤ 2*c.p.children.card - (c.unusedᶜ : Shore c.p.Q).card/4 + 4*c.p.error ∧
      (∀ u ∈ c.p.C, ∀ v ∈ c.p.C, c.p.G.joined (c.p.F ∪ H) u v) ∧
      c.p.G.localDeferrals c.p.F c.p.X H = ∅ := by
  obtain ⟨M,hM⟩ := cycle_certificate
  let finish := (Machine.takeFramePayload.pairOutput M).compose (Machine.zipMasks (· || ·))
  refine ⟨cycleCoreWire.machine.compose finish,?_⟩
  intro c
  obtain ⟨B,hB,hRun,hCost,hProtect⟩ := hM c
  let H := c.core ∪ B
  have hOp := Machine.runs_zipMasks (· || ·) (setWord c.core) (setWord B) (by simp [setWord])
  rw [zipMasks_setWord (· || ·) _ _ H (fun e => by simp only [H,mem_union,Bool.decide_or])] at hOp
  have hCore := Machine.runs_takeFramePayload c.p.data.word (setWord c.core)
  have hRun' := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ (cycleCertificateWord c) _ _ hCore hRun) hOp
  have hUnion : c.installed ∪ B = c.p.F ∪ H := union_assoc _ _ _
  have hProt (e : E c.p.G) (he : e ∈ c.p.X \ H) : c.p.G.protectedLabel (c.p.F ∪ H) e := by
    rw [← hUnion]
    exact hProtect e he
  have hC0 := c.core_card_bound
  have hH : (H.card : ℝ) ≤ (c.core.card : ℝ)+(B.card : ℝ) := by exact_mod_cast card_union_le c.core B
  refine ⟨H,union_subset c.core_candidates hB,Machine.runs_compose _ _ _ _ _ (cycleCoreWire.runs c) hRun',
    by linarith only [hC0,hH,hCost],?_,?_⟩
  · intro u hu v hv
    apply c.p.G.joined_by_replacing_labels _ (c.p.valid.2.2.2.2.2.1 u hu v hv)
    intro e he
    by_cases h : e ∈ H
    · exact c.p.G.joined_of_mem (mem_union_right _ h)
    · exact ((c.p.G.robust_iff_erase _ _ _).mp (hProt e (mem_sdiff.mpr ⟨he,h⟩))).1
  · apply eq_empty_iff_forall_notMem.mpr
    exact fun e he => (mem_filter.mp he).2 (hProt e (mem_filter.mp he).1)

end WeightedECSS.Bank
