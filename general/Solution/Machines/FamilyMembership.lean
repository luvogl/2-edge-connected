module

public import Solution.Machines.FamilyEncoding
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Determinism
import Solution.Machines.FrameOperations
import Solution.Machines.MaskTests
import Solution.Machines.RecordProducts
import Mathlib.Tactic

/-! Test whether a supplied mask is one of the masks in a fixed-width family. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

private def equalFamilyMask : Machine :=
  (Machine.mapSharedRecords Machine.equalMasks).compose Machine.anyBit

private theorem equalFamilyMask_runs {n : ℕ} (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) :
    equalFamilyMask.runs (frameWord (setWord S) (wordBatch (familyMasks F))) [decide (S ∈ F)] := by
  let hit (w : Word) : Word := [decide (w = setWord S)]
  have h := Machine.runs_mapSharedRecords Machine.equalMasks (setWord S) (familyMasks F) id hit (fun w hw => by
    obtain ⟨U,_,rfl⟩ := (mem_familyMasks F w).mp hw
    have he : setWord U = setWord S ↔ U = S := ⟨fun h => setWord_injective h,congrArg setWord⟩
    simpa only [hit,id_eq,he] using Machine.runs_equalMasks U S)
  have hHit : ((familyMasks F).flatMap hit).any id = decide (S ∈ F) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · intro hA
      obtain ⟨b,hb,rfl⟩ := List.any_eq_true.mp hA
      obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp hb
      have he : w = setWord S := of_decide_eq_true (List.mem_singleton.mp h).symm
      obtain ⟨U,hU,hU'⟩ := (mem_familyMasks F _).mp hw
      exact setWord_injective (hU'.trans he) ▸ hU
    · intro h
      exact List.any_eq_true.mpr ⟨true,List.mem_flatMap.mpr ⟨setWord S,(mem_familyMasks F _).mpr ⟨S,h,rfl⟩,by simp [hit]⟩,rfl⟩
  exact Machine.runs_compose _ _ _ _ _ (by simpa only [List.map_id] using h)
    (by simpa only [hHit] using Machine.runs_anyBit ((familyMasks F).flatMap hit))

def Machine.memberMaskFamily : Machine :=
  let raw := Machine.takeFramePayload
  let size := Machine.keepFrameContext
  let shore := raw.compose Machine.keepFrameContext
  let family := raw.compose Machine.takeFramePayload
  (shore.pairOutput ((size.pairOutput family).compose Machine.frameFamily)).compose equalFamilyMask

theorem Machine.runs_memberMaskFamily {n : ℕ} (S : Finset (Fin n)) (F : Finset (Finset (Fin n))) (hn : 0 < n) :
    Machine.memberMaskFamily.runs (frameWord (List.replicate n true) (frameWord (setWord S) (familyWord F))) [decide (S ∈ F)] := by
  let payload := frameWord (setWord S) (familyWord F)
  let w := frameWord (List.replicate n true) payload
  have hw := Machine.runs_takeFramePayload (List.replicate n true) payload
  have hs := Machine.runs_compose _ _ w _ _ hw (Machine.runs_keepFrameContext (setWord S) (familyWord F))
  have hf := Machine.runs_compose _ _ w _ _ hw (Machine.runs_takeFramePayload (setWord S) (familyWord F))
  have hready := Machine.runs_pairOutput _ _ w _ _ (Machine.runs_keepFrameContext (List.replicate n true) payload) hf
  have hb := Machine.runs_compose _ _ w _ _ hready (Machine.runs_frameMaskFamily hn F)
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hs hb) (equalFamilyMask_runs S F)

end WeightedECSS
