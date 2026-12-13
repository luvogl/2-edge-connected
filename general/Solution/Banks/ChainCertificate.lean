module

public import Solution.Banks.ComponentCandidates
public import Solution.Banks.ResidualBudget
public import Solution.Banks.ScopedCertificate
import all Solution.Banks.ScopedCertificate
import all Solution.Banks.ResidualBudget
import all Solution.Banks.BankScope
import all Solution.Banks.BankWeights
import all Solution.Banks.PathConnectors
import all Solution.Banks.PairEncoding
import all Solution.Banks.Input
import Solution.Graph.Connectivity
import Solution.Graph.ForestPaths
import Solution.Graph.RobustConnectivity
import Solution.Machines.Composition
import Solution.Machines.MaskOperations
import Solution.Paths.InducedMask
import Solution.Paths.PieceStructure
import Mathlib.Tactic

/-! Protect all labels between the temporary chains with a scoped mixed certificate. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph Finset
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Bank

private def workingChains (p : Problem) (J : Edges p.G) : Edges p.G :=
  (p.F \ p.R) ∪ J

private def scopedChains (p : Problem) (J : Edges p.G) : Edges p.G :=
  p.G.internal (workingChains p J) p.C

private theorem Problem.scoped_chain_components (p : Problem) {J : Edges p.G} (hJ : J ⊆ p.X) :
    p.G.bankChildren (scopedChains p J) p.C = p.G.bankChildren (workingChains p J) p.C := by
  let A := workingChains p J
  have hAS : A ⊆ p.F ∪ p.X := union_subset_union sdiff_subset hJ
  exact p.internal_preserves_scope hAS

private theorem Problem.scoped_chain_paths (p : Problem) {J : Edges p.G}
    (hJ : J ⊆ p.G.internal p.X (p.U.biUnion id))
    (hF : p.G.forest (p.F ∪ J))
    (hV : ∀ v ∈ p.U.biUnion id, p.G.degree (p.F ∪ J) v ≤ 2) :
    p.G.paths (scopedChains p J) := by
  let A := scopedChains p J
  have hSub : A ⊆ p.F ∪ J := (filter_subset _ _).trans (union_subset_union sdiff_subset Subset.rfl)
  refine ⟨p.G.forest_mono hF hSub,fun v => ?_⟩
  by_cases hv : v ∈ p.U.biUnion id
  · exact (p.G.degree_mono hSub v).trans (hV v hv)
  · by_cases hC : v ∈ p.C
    · have hJ0 : p.G.cut J {v} = ∅ := by
        apply (p.G.cut_eq_empty_iff _ _).mpr
        intro e he
        have hI := mem_filter.mp (hJ he)
        simp only [mem_singleton]
        exact iff_of_false (fun h => hv (h ▸ hI.2.1)) (fun h => hv (h ▸ hI.2.2))
      apply (p.G.degree_mono (filter_subset _ _) v).trans
      change p.G.degree (workingChains p J) v ≤ _
      unfold degree workingChains
      rw [p.G.cut_union,hJ0,union_empty]
      exact p.valid.2.2.2.2.2.2.2.1 v hC
    · have h0 : p.G.cut A {v} = ∅ := by
        apply (p.G.cut_eq_empty_iff _ _).mpr
        intro e he
        have hh := mem_filter.mp he
        simp only [mem_singleton]
        exact iff_of_false (fun h => hC (h ▸ hh.2.1)) (fun h => hC (h ▸ hh.2.2))
      simp [degree,A,h0]

private abbrev CertData := (p : Problem) × Edges p.G

private def certInputWord (a : CertData) : Word :=
  frameWord a.1.data.word (setWord a.2)

private def certForest : WordQuery certInputWord (fun a => setWord (scopedChains a.1 a.2)) :=
  let raw := WordQuery.id certInputWord
  let parsed := raw.left.left
  let f := parsed.right.right.right.left
  let r := parsed.right.right.right.right.right.left
  let scope := parsed.right.right.right.right.right.right.left
  let kept := (f.pair r).mapOutput (Machine.zipMasks (fun a b => a && !b)) (fun p => by
    have h := Machine.runs_zipMasks (fun a b => a && !b) (setWord p.1.F) (setWord p.1.R) (by simp [setWord])
    rwa [zipMasks_setWord (fun a b => a && !b) _ _ (p.1.F \ p.1.R)
      (fun e => by simp only [mem_sdiff,decide_not,Bool.decide_and])] at h)
  let mask := (kept.pair raw.right).mapOutput (Machine.zipMasks (· || ·)) (fun p => by
    have h := Machine.runs_zipMasks (· || ·) (setWord (p.1.F \ p.1.R)) (setWord p.2) (by simp [setWord])
    rwa [zipMasks_setWord (· || ·) _ _ (workingChains p.1 p.2) (fun e => by simp [workingChains,Bool.decide_or])] at h)
  (parsed.left.pair (mask.pair scope)).mapOutput Machine.induceEdgeMask
    (fun p => Machine.runs_induceEdgeMask p.1.G (workingChains p.1 p.2) p.1.C)

private def certInput (p : CertData) : ScopedInput :=
  ⟨p.1.G,p.1.C,scopedChains p.1 p.2,p.1.G.componentCandidates (scopedChains p.1 p.2) p.1.X,
    card_pos.mpr p.1.scope_nonempty⟩

private def prepareChainCertificate : WordQuery certInputWord (ScopedInput.word ∘ certInput) :=
  let parsed := (WordQuery.id certInputWord).left.left
  let x := parsed.right.right.right.right.left
  let scope := parsed.right.right.right.right.right.right.left
  let cross := (parsed.left.pair (certForest.pair x)).mapOutput Machine.componentCandidates
    (fun p => Machine.runs_componentCandidates p.1.G (scopedChains p.1 p.2) p.1.X)
  parsed.left.pair (scope.pair (certForest.pair cross))

private theorem chain_certificate : ∃ M : Machine, ∀ (p : Problem) (J : Edges p.G),
    J ⊆ p.G.internal p.X (p.U.biUnion id) → p.G.forest (p.F ∪ J) →
    (∀ v ∈ p.U.biUnion id, p.G.degree (p.F ∪ J) v ≤ 2) →
    ∃ B, M.runs (certInputWord ⟨p,J⟩) (setWord B) ∧
      B ⊆ p.G.componentCandidates (scopedChains p J) p.X ∧
      B.card ≤ 4*(p.G.bankChildren (workingChains p J) p.C).card ∧
      ∀ e ∈ p.G.componentCandidates (scopedChains p J) p.X \ B,
        p.G.protectedLabel ((p.F ∪ J) ∪ B) e := by
  obtain ⟨M,hM⟩ := scoped_mixed_certificate
  refine ⟨prepareChainCertificate.machine.compose M,?_⟩
  intro p J hJ hForest hDeg
  let A := scopedChains p J
  let X := p.G.componentCandidates A p.X
  have hA : A ⊆ p.G.internal univ p.C := filter_subset_filter _ (subset_univ _)
  have hX : X ⊆ p.G.internal univ p.C := (filter_subset _ _).trans p.valid.2.2.2.2.1
  have hBetween : p.G.betweenChildren A X := fun e he => (mem_filter.mp he).2
  obtain ⟨B,hBX,hRun,hCost,hProtect⟩ := hM p.G p.C A X (card_pos.mpr p.scope_nonempty) hA hX
    (p.scoped_chain_paths hJ hForest hDeg) hBetween
  have hJX : J ⊆ p.X := hJ.trans (filter_subset _ _)
  change B.card ≤ 4*(p.G.bankChildren (scopedChains p J) p.C).card at hCost
  rw [p.scoped_chain_components hJX] at hCost
  refine ⟨B,Machine.runs_compose _ _ _ _ _ (prepareChainCertificate.runs ⟨p,J⟩) hRun,hBX,hCost,?_⟩
  intro e he
  apply p.G.robust_mono _ (hProtect e he)
  exact union_subset_union ((filter_subset _ _).trans (union_subset_union sdiff_subset Subset.rfl)) Subset.rfl

end WeightedECSS.Bank
