module

public import Solution.Terminal.ProfileEncoding
import all Solution.Terminal.ProfileEncoding
import all Solution.Terminal.TrimEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.RecordProducts
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Check the individual demand rows and retain the first violated block. -/

public section
noncomputable section
set_option autoImplicit false
open WeightedECSS.Graph
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private abbrev DemandRow := (a : ProfileInput) × Shore a.G

private def demandRowWord (b : DemandRow) : Word := frameWord (terminalProfileWord b.1 b.2) []

private def demandFail (a : ProfileInput) (v : Shore a.G) : Prop :=
  a.G.terminalDegree a.T a.x v + terminalPenaltyValue (a.T.penalty v) a.x < a.T.demand v

private theorem demand_fail_iff (a : ProfileInput) (v : Shore a.G) :
    demandFail a v ↔ ¬ a.G.demandHolds a.T v (realPoint a.x) := by
  rw [demandFail,Graph.demandHolds,Graph.demandSlack,not_le,sub_neg]
  rw [← a.G.matchMass_cast,← terminalPenaltyValue_cast]
  norm_cast

private def checkDemandRow : WordQuery demandRowWord
    (fun b => if demandFail b.1 b.2 then batchEntryWord (setWord b.2) else []) :=
  let raw := (WordQuery.id demandRowWord).left
  let demand := raw.right.left.ratNaturals
  let deg := raw.right.right.right.left
  let penalty := raw.right.right.right.right.left
  (((deg.addRat penalty).lessRat demand).choose raw.left.frame (WordQuery.const demandRowWord [])).castOutput
    (fun b => by
      have he : (decide (b.1.G.terminalDegree b.1.T b.1.x b.2 + terminalPenaltyValue (b.1.T.penalty b.2) b.1.x <
        (b.1.T.demand b.2 : ℚ)) = true) = demandFail b.1 b.2 := decide_eq_true_eq
      exact ite_congr he (fun _ => rfl) (fun _ => rfl))

private def demandFailures (a : ProfileInput) : List (Shore a.G) :=
  (a.G.orderedTerminals a.T).filter (fun v => decide (demandFail a v))

private def demandFailureBatch : WordQuery profileTable (fun a => wordBatch ((demandFailures a).map setWord)) :=
  let raw := WordQuery.id profileTable
  ((WordQuery.const profileTable []).pair raw).mapOutput (Machine.mapSharedRecords checkDemandRow.machine) fun a => by
    let B := a.G.orderedTerminals a.T
    have h := Machine.runs_mapSharedRecords checkDemandRow.machine [] B (terminalProfileWord a)
      (fun v => if demandFail a v then batchEntryWord (setWord v) else []) (fun v _ => checkDemandRow.runs ⟨a,v⟩)
    have hEq : B.flatMap (fun v => if demandFail a v then batchEntryWord (setWord v) else []) =
        wordBatch ((B.filter (fun v => decide (demandFail a v))).map setWord) := by
      induction B with
      | nil => rfl
      | cons b B ih =>
        by_cases h : demandFail a b <;>
          simp only [h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.filter_cons,
            List.flatMap_cons,wordBatch,List.map_cons,List.nil_append] at ih ⊢ <;> rw [ih]
    rw [hEq] at h
    exact h

private def flagDemandFailure : Machine :=
  let bad := Machine.keepFrameContext
  let reply := (Machine.constantWord [true]).concatOutput bad
  Machine.anyBit.chooseQuery reply (Machine.constantWord [false])

private theorem runs_flagDemandFailure (a : ProfileInput) :
    flagDemandFailure.runs (wordBatch ((demandFailures a).map setWord))
      (match demandFailures a with | [] => [false] | v::_ => true :: setWord v) := by
  let xs := demandFailures a
  change flagDemandFailure.runs (wordBatch (xs.map setWord)) (match xs with | [] => [false] | v::_ => _)
  cases xs with
  | nil =>
    have h := Machine.runs_anyBit []
    exact Machine.runs_chooseQuery _ _ _ h (by simp) (fun _ => Machine.runs_constantWord [] [false])
  | cons v vs =>
    let tail := wordBatch (vs.map setWord)
    let w := wordBatch ((v::vs).map setWord)
    have wEq : w = frameWord (setWord v) tail := by
      simp only [w,tail,wordBatch,List.map_cons,List.flatMap_cons,frameWord,batchEntryWord,List.append_assoc,List.cons_append]
    have hAny : w.any id = true := by
      rw [wEq]
      have hN : (setWord v).length ≠ 0 := by
        simpa only [setWord,List.length_ofFn] using a.positiveVertices.ne'
      simp only [frameWord,List.any_append,List.any_replicate,id_eq,if_neg hN,Bool.true_or]
    have h := Machine.runs_anyBit w
    rw [hAny] at h
    have hMask := Machine.runs_keepFrameContext (setWord v) tail
    rw [← wEq] at hMask
    exact Machine.runs_chooseQuery _ _ _ h
      (fun _ => Machine.runs_concatOutput _ _ w _ _ (Machine.runs_constantWord w [true]) hMask) (by simp)

private def demandWitness : Machine := demandFailureBatch.machine.compose flagDemandFailure

private theorem runs_demandWitness (a : ProfileInput) :
    (demandWitness.runs (profileTable a) [false] ∧ ∀ v ∈ a.T.blocks, a.G.demandHolds a.T v (realPoint a.x)) ∨
    ∃ v ∈ a.T.blocks, demandWitness.runs (profileTable a) (true :: setWord v) ∧ ¬ a.G.demandHolds a.T v (realPoint a.x) := by
  have h := Machine.runs_compose _ _ _ _ _ (demandFailureBatch.runs a) (runs_flagDemandFailure a)
  cases he : demandFailures a with
  | nil =>
    rw [he] at h
    refine Or.inl ⟨h,fun v hv => ?_⟩
    by_contra hb
    have hh : v ∈ demandFailures a := List.mem_filter.mpr
      ⟨(a.G.orderedTerminals_mem a.T v).mpr hv,decide_eq_true ((demand_fail_iff a v).mpr hb)⟩
    rw [he] at hh
    exact List.not_mem_nil hh
  | cons v vs =>
    rw [he] at h
    have hv : v ∈ demandFailures a := he.symm ▸ List.mem_cons_self
    obtain ⟨hBlock,hBad⟩ := List.mem_filter.mp hv
    exact Or.inr ⟨v,(a.G.orderedTerminals_mem a.T v).mp hBlock,h,(demand_fail_iff a v).mp (of_decide_eq_true hBad)⟩

end WeightedECSS
