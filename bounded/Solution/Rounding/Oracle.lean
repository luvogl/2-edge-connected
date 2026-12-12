module

public import Solution.Rounding.OraclePrecheck
public import Solution.Rounding.OraclePacking
public import Solution.Rounding.OraclePaths
import Solution.Graph.DegreeAccounting
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.WordTransforms

/-! Combine the checks, packing branch, and path branch into a separation oracle. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph

namespace OracleInput

private def regime (K : ℚ) (hK : 1 ≤ K) : Machine :=
  ((slackLarge K).orBit (deltaLarge K)).machine.chooseQuery (packingBranch K) (pathBranch K hK)

private lemma runs_regime (a : OracleInput) (K : ℚ) (hx : a.G.context K (realPoint a.guide))
    (hBudget : a.G.z (realPoint a.guide) ≤ (a.budget : ℝ)) :
    ∃ r : a.G.Reply, (regime K hx.1).runs a.word (r.word a.G) ∧ r.correct a.G K (realPoint a.guide) a.budget := by
  have hz : 0 < a.G.z (realPoint a.guide) := by
    obtain ⟨_,_,_,_,_,hOne,hm,hz,_,_,_⟩ := degree_accounting a.G K _ hx
    exact zero_lt_one.trans_le ((by exact_mod_cast hOne : (1 : ℝ) ≤ a.G.k).trans (hm.trans hz))
  have hTest := ((slackLarge K).orBit (deltaLarge K)).runs a
  change Machine.runs _ a.word [decide (gamma K * a.spend ≤ a.slackNumerator) ||
    decide (gamma K * a.spend ≤ a.deltaNumerator)] at hTest
  by_cases h : gamma K * a.spend ≤ a.slackNumerator ∨ gamma K * a.spend ≤ a.deltaNumerator
  · have hTrue : (decide (gamma K * a.spend ≤ a.slackNumerator) || decide (gamma K * a.spend ≤ a.deltaNumerator)) = true := by
      simpa only [Bool.or_eq_true,decide_eq_true_eq] using h
    rw [hTrue] at hTest
    have hlarge := h.imp (a.slackLarge_iff K hz).mp (a.deltaLarge_iff K hz).mp
    obtain ⟨r,hRun,hCorrect⟩ := runs_packingBranch a K hx hBudget hlarge
    exact ⟨r,Machine.runs_chooseQuery _ _ _ hTest (fun _ => hRun) (by simp),hCorrect⟩
  · have hs : ¬ gamma K * a.spend ≤ a.slackNumerator := fun hh => h (Or.inl hh)
    have hδ : ¬ gamma K * a.spend ≤ a.deltaNumerator := fun hh => h (Or.inr hh)
    simp only [decide_eq_false hs,decide_eq_false hδ,Bool.or_self] at hTest
    have hSmall := lt_of_not_ge (fun hh => hs ((a.slackLarge_iff K hz).mpr hh))
    have hDelta := lt_of_not_ge (fun hh => hδ ((a.deltaLarge_iff K hz).mpr hh))
    obtain ⟨r,hRun,hCorrect⟩ := runs_pathBranch a K hx hBudget hSmall hDelta
    exact ⟨r,Machine.runs_chooseQuery _ _ _ hTest (by simp) (fun _ => hRun),hCorrect⟩

def roundingOracle (K : ℚ) (hK : 1 ≤ K) : Machine :=
  let result := Machine.keepFrameContext
  let found := result.compose Machine.firstBit
  let early := result.compose Machine.dropBit
  let later := Machine.takeFramePayload.compose (regime K hK)
  (precheck.pairOutput Machine.identityWord).compose (found.chooseQuery early later)

theorem runs_roundingOracle (a : OracleInput) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ a.G.n)
    (hN : a.G.normal K) (hf : a.G.feasible univ) :
    ∃ r : a.G.Reply, (roundingOracle K hK).runs a.word (r.word a.G) ∧ r.correct a.G K (realPoint a.guide) a.budget := by
  rcases runs_precheck a K (Nat.zero_lt_of_lt hn) with ⟨hBudget,hCut,hRun⟩ | ⟨r,hCorrect,hRun⟩
  · obtain ⟨r,hRegime,hCorrect⟩ := runs_regime a K ⟨hK,hn,hN,hf,hCut⟩ hBudget
    have hp := Machine.runs_pairOutput _ _ a.word _ _ hRun (Machine.runs_identityWord a.word)
    have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext [false] a.word) (Machine.runs_firstBit false [])
    have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload [false] a.word) hRegime
    exact ⟨r,Machine.runs_compose _ _ _ _ _ hp (Machine.runs_chooseQuery _ _ _ ht (by simp) (fun _ => hOut)),hCorrect⟩
  · let w := r.word a.G
    have hp := Machine.runs_pairOutput _ _ a.word _ _ hRun (Machine.runs_identityWord a.word)
    have ht := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (true :: w) a.word) (Machine.runs_firstBit true w)
    have hOut := Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (true :: w) a.word) (Machine.runs_dropBit true w)
    exact ⟨r,Machine.runs_compose _ _ _ _ _ hp (Machine.runs_chooseQuery _ _ _ ht (fun _ => hOut) (by simp)),hCorrect⟩

end OracleInput

/-- The separator either carries the violated row index or returns a purchase. -/
theorem rounding_oracle (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine,
    ∀ (G : Graph) (g : Guide G) (B : ℚ), 2 ≤ G.n → G.normal K → G.feasible univ → 1 ≤ B →
      ∃ a : Reply G, M.runs (graphWord G ++ guideWord g ++ ratWord B) (a.word G) ∧
        a.correct G K (realPoint g) B := by
  refine ⟨OracleInput.roundingOracle K hK,?_⟩
  intro G g B hn hN hf _
  simpa only [OracleInput.word,List.append_assoc] using
    OracleInput.runs_roundingOracle ⟨G,g,B⟩ K hK hn hN hf

end BoundedWeights
