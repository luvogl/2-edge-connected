module

public import Solution.Machines.FamilyEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Determinism

import Solution.Machines.FrameOperations
import Solution.Machines.MaskTests
import Solution.Machines.RecordProducts
import Mathlib.Tactic

/-! Check whether one mask of a recorded family contains the marked shore. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def coveredByFamily : Machine :=
  (Machine.mapSharedRecords (Machine.swapFrame.compose Machine.subsetMask)).compose Machine.anyBit

private theorem coveredByFamily_runs {n : ℕ} (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    coveredByFamily.runs (frameWord (setWord S) (wordBatch (familyMasks F))) [decide (∃ U ∈ F, S ⊆ U)] := by
  have hw (w : Word) (h : w ∈ familyMasks F) : ∃ U ∈ F, setWord U = w := (mem_familyMasks F w).mp h
  let test (w : Word) := [decide (∃ U ∈ F, setWord U = w ∧ S ⊆ U)]
  have h := Machine.runs_mapSharedRecords (Machine.swapFrame.compose Machine.subsetMask) (setWord S) (familyMasks F) id test (fun w h => by
    obtain ⟨U,hU,rfl⟩ := hw w h
    have he : (∃ V ∈ F, setWord V = setWord U ∧ S ⊆ V) ↔ S ⊆ U := by
      refine ⟨?_,fun h => ⟨U,hU,rfl,h⟩⟩
      rintro ⟨V,_,he,hv⟩
      exact setWord_injective he ▸ hv
    simpa only [test,id_eq,he] using Machine.runs_compose _ _ _ _ _
      (Machine.runs_swapFrame (setWord U) (setWord S)) (Machine.runs_subsetMask S U))
  have he : ((familyMasks F).flatMap test).any id = decide (∃ U ∈ F, S ⊆ U) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · intro hA
      obtain ⟨b,hb,rfl⟩ := List.any_eq_true.mp hA
      obtain ⟨w,_,h⟩ := List.mem_flatMap.mp hb
      obtain ⟨U,hU,_,hs⟩ := of_decide_eq_true (List.mem_singleton.mp h).symm
      exact ⟨U,hU,hs⟩
    · rintro ⟨U,hU,hS⟩
      exact List.any_eq_true.mpr ⟨true,List.mem_flatMap.mpr ⟨setWord U,(mem_familyMasks F _).mpr ⟨U,hU,rfl⟩,
        List.mem_singleton.mpr (decide_eq_true ⟨U,hU,rfl,hS⟩).symm⟩,rfl⟩
  exact Machine.runs_compose _ _ _ _ _ (by simpa only [List.map_id] using h)
    (by simpa only [he] using Machine.runs_anyBit ((familyMasks F).flatMap test))

def Machine.coveredByMaskFamily : Machine :=
  let raw := Machine.takeFramePayload
  let shore := raw.compose Machine.keepFrameContext
  let family := raw.compose Machine.takeFramePayload
  (shore.pairOutput ((Machine.keepFrameContext.pairOutput family).compose Machine.frameFamily)).compose coveredByFamily

theorem Machine.runs_coveredByMaskFamily {n : ℕ} (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) (hn : 0 < n) :
    Machine.coveredByMaskFamily.runs (frameWord (List.replicate n true) (frameWord (setWord S) (familyWord F)))
      [decide (∃ U ∈ F, S ⊆ U)] := by
  let payload := frameWord (setWord S) (familyWord F)
  let w := frameWord (List.replicate n true) payload
  have hw := Machine.runs_takeFramePayload (List.replicate n true) payload
  have hs := Machine.runs_compose _ _ w _ _ hw (Machine.runs_keepFrameContext (setWord S) (familyWord F))
  have hf := Machine.runs_compose _ _ w _ _ hw (Machine.runs_takeFramePayload (setWord S) (familyWord F))
  have hready := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_keepFrameContext (List.replicate n true) payload) hf
  have hb := Machine.runs_compose _ _ w _ _ hready (Machine.runs_frameMaskFamily hn F)
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ _ _ _ hs hb) (coveredByFamily_runs S F)

end WeightedECSS
