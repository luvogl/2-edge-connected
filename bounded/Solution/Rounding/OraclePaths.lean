module

public import Solution.Paths.CompletionMachine
public import Solution.Paths.OutcomeEnumeration
public import Solution.Paths.PromotionEncoding
public import Solution.Rounding.OraclePurchase
import Solution.Graph.DegreeAccounting
import Solution.Machines.Composition
import Solution.Machines.MaskOperations
import Solution.Machines.RecordProducts
import Solution.Machines.WordTransforms
import Solution.Paths.BranchCost
import Solution.Probability.Conditional
import Solution.Rounding.Decision

/-! Complete the path outcomes and return the first affordable lifted purchase. -/

public section
noncomputable section
open Finset hiding expect
set_option autoImplicit false

namespace BoundedWeights.OracleInput

open Graph

private abbrev PathData := (a : OracleInput) × Edges a.G

private def pathData (x : PathData) : Word := frameWord (x.1.promotedInput x.2).word x.1.word

private abbrev PathJob := (x : PathData) × Edges x.1.G

private def pathJobWord (x : PathJob) : Word := frameWord (setWord x.2) (pathData x.1)

private abbrev FinishedPath := (x : PathJob) × Edges x.1.1.G

private def finishedPathWord (x : FinishedPath) : Word := frameWord (setWord x.2) (pathJobWord x.1)

private def liftPath : WordQuery finishedPathWord (fun x => purchaseWord ⟨x.1.1.1,x.2 ∩ x.1.1.1.G.links⟩) :=
  let fields := WordQuery.id finishedPathWord
  let original := fields.right.right.right
  let links := original.pipe (linksMask.reindex (fun x : FinishedPath => x.1.1.1))
  (fields.left.intersectMask links).pair original

private def pathCandidate (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let fields := WordQuery.id pathJobWord
  let input := fields.left.pair fields.right.left
  let complete := input.machine.compose (completePath K hK)
  (complete.pairOutput Machine.identityWord).compose (liftPath.machine.compose (purchaseRecord K))

private lemma runs_pathCandidate (a : OracleInput) (R M H : Edges a.G) (K : ℚ) (hK : 1 ≤ K)
    (hRun : (completePath K hK).runs (frameWord (setWord M) (a.promotedInput R).word) (setWord H)) :
    (pathCandidate K hK).runs (pathJobWord ⟨⟨a,R⟩,M⟩)
      (if purchaseAffordable K a (H ∩ a.G.links) then batchEntryWord (Reply.word a.G (.buy (H ∩ a.G.links))) else []) := by
  let x : PathJob := ⟨⟨a,R⟩,M⟩
  let f := WordQuery.id pathJobWord
  have hc := Machine.runs_compose _ _ _ _ _ ((f.left.pair f.right.left).runs x) hRun
  have hr := Machine.runs_pairOutput _ _ (pathJobWord x) _ _ hc (Machine.runs_identityWord (pathJobWord x))
  have hPurchase := Machine.runs_compose _ _ _ _ _ (liftPath.runs ⟨x,H⟩) (runs_purchaseRecord K a (H ∩ a.G.links))
  exact Machine.runs_compose _ _ _ _ _ hr hPurchase

def pathBranch (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let outcomes := Machine.keepFrameContext.compose (enumerateOutcomes K hK)
  (promoteForPaths.pairOutput Machine.identityWord).compose
    ((Machine.identityWord.pairOutput outcomes).compose ((Machine.mapSharedRecords (pathCandidate K hK)).compose Machine.keepFrameContext))

theorem runs_pathBranch (a : OracleInput) (K : ℚ) (hx : a.G.context K (realPoint a.guide))
    (hBudget : a.G.z (realPoint a.guide) ≤ (a.budget : ℝ))
    (hs : a.G.slack (realPoint a.guide)/a.G.z (realPoint a.guide) < gamma K)
    (hδ : a.G.delta (realPoint a.guide) < gamma K) :
    ∃ r : a.G.Reply, (pathBranch K hx.1).runs a.word (r.word a.G) ∧ r.correct a.G K (realPoint a.guide) a.budget := by
  classical
  obtain ⟨R,hPromote,hContext,hz,hLift⟩ := runs_promoteForPaths a K hx hs hδ
  let p := a.promotedInput R
  let x := realPoint p.guide
  let N := p.G
  obtain ⟨xs,w,hEnum,hMembers,hW,hSum,hCost,hCount⟩ := runs_enumerateOutcomes p K hx.1 hContext
  have hOutcome (M : Edges N) (hm : M ∈ xs) : N.pathOutcome (N.free ∪ M) := by
    obtain ⟨d,hd,he⟩ := (hMembers M).mp hm
    exact he ▸ (hW d hd).2.1
  let hPick (M : Edges N) (hm : M ∈ xs) := runs_completePath p K hx.1 hContext M (hOutcome M hm)
  let H (M : Edges N) : Edges N := if hm : M ∈ xs then (hPick M hm).choose else ∅
  have hH (M : Edges N) (hm : M ∈ xs) :
      (completePath K hx.1).runs (frameWord (setWord M) p.word) (setWord (H M)) ∧ N.purchase (H M) ∧
        (N.price (H M) : ℝ) ≤ N.price M + (6*(K : ℝ)*(N.components (N.free ∪ M)).card +
          (4*(K : ℝ)*N.k/(layers K : ℝ) + 4*(K : ℝ)*N.slack x +
            2*Real.sqrt (2*(K : ℝ)*N.k*((layers K : ℝ)+1)*N.delta x*N.z x))) := by
    simpa only [H,dite_eq_left hm] using (hPick M hm).choose_spec
  have hwMem (d : Edges N × ℝ) (hd : d ∈ w) : d.1 ∈ xs := (hMembers d.1).mpr ⟨d,hd,rfl⟩
  have hExpect := path_candidates_bound N K x hContext w ⟨fun d hd => (hW d hd).1,hSum⟩ hCost hCount H
    (fun d hd => (hH d.1 (hwMem d hd)).2.2)
  have hzPos : 0 < a.G.z (realPoint a.guide) := by
    obtain ⟨_,_,_,_,_,hOne,hm,hz,_,_,_⟩ := degree_accounting a.G K _ hx
    exact zero_lt_one.trans_le ((by exact_mod_cast hOne : (1 : ℝ) ≤ a.G.k).trans (hm.trans hz))
  have hLimit := hExpect.2.2 _ hzPos hz
  obtain ⟨d,hd,hBest⟩ := exists_le_expect w (fun d hd => (hW d hd).1) hSum (fun M => N.price (H M))
  let A (M : Edges N) : Edges a.G := H M ∩ a.G.links
  have hβ : 0 ≤ (2:ℝ)-4*(sigma K:ℝ) := (by norm_num : (0:ℝ) ≤ 1301/1000).trans (rounding_factor_lower hx.1)
  have hFit : purchaseAffordable K a (A d.1) := by
    have hPrice : (a.G.price (A d.1) : ℝ) ≤ N.price (H d.1) := by
      exact_mod_cast (hLift (H d.1) (hH d.1 (hwMem d hd)).2.1).2
    exact (purchaseAffordable_iff K a _).mpr (hPrice.trans (hBest.trans (hLimit.le.trans
      ((mul_le_mul_of_nonneg_right (rounding_factor_lower hx.1) hzPos.le).trans (mul_le_mul_of_nonneg_left hBudget hβ)))))
  let answers (M : Edges N) : Option a.G.Reply :=
    if purchaseAffordable K a (A M) then some (.buy (A M)) else none
  obtain ⟨r,⟨M,hM,hr⟩,hFirst⟩ := exists_firstReply (pathCandidate K hx.1) (pathData ⟨a,R⟩) xs setWord answers
    (fun M hm => by
      have hRun := runs_pathCandidate a R M (H M) K hx.1 (hH M hm).1
      change (pathCandidate K hx.1).runs (pathJobWord ⟨⟨a,R⟩,M⟩) _
      have he : (answers M).elim [] (fun r => batchEntryWord (r.word a.G)) =
          if purchaseAffordable K a (H M ∩ a.G.links) then
            batchEntryWord (Reply.word a.G (.buy (H M ∩ a.G.links))) else [] := by
        by_cases hOK : purchaseAffordable K a (A M) <;>
          simp only [answers,hOK,ite_true,ite_false,Option.elim_some,Option.elim_none,A]
      rw [he]
      exact hRun)
    ⟨d.1,hwMem d hd,by simp only [answers,hFit,ite_true,Option.isSome_some]⟩
  have hCorrect : r.correct a.G K (realPoint a.guide) a.budget := by
    by_cases hOK : purchaseAffordable K a (A M)
    · simp only [answers,hOK,ite_true,Option.some.injEq] at hr
      subst r
      exact ⟨(hLift (H M) (hH M hM).2.1).1,(purchaseAffordable_iff K a _).mp hOK⟩
    · simp only [answers,hOK,ite_false,reduceCtorEq] at hr
  have hPrep := Machine.runs_pairOutput _ _ a.word _ _ hPromote (Machine.runs_identityWord a.word)
  have hOutcomes := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext p.word a.word) hEnum
  have hBatch := Machine.runs_pairOutput _ _ (pathData ⟨a,R⟩) _ _
    (Machine.runs_identityWord (pathData ⟨a,R⟩)) hOutcomes
  exact ⟨r,Machine.runs_compose _ _ _ _ _ hPrep (Machine.runs_compose _ _ _ _ _ hBatch hFirst),hCorrect⟩

end BoundedWeights.OracleInput
