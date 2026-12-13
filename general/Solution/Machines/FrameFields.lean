module

public import Solution.Machines.Framing
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read any fixed field from a nested record of framed words. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

@[expose] def frameFields (fields : List Word) (tail : Word := []) : Word := fields.foldr frameWord tail

noncomputable def Machine.dropFrameFields : ℕ → Machine
  | 0 => Machine.identityWord
  | n+1 => Machine.takeFramePayload.compose (Machine.dropFrameFields n)

theorem Machine.runs_dropFrameFields (fields : List Word) (tail : Word) (n : ℕ) (hn : n ≤ fields.length) :
    (Machine.dropFrameFields n).runs (frameFields fields tail) (frameFields (fields.drop n) tail) := by
  induction n generalizing fields with
  | zero => exact Machine.runs_identityWord _
  | succ n ih =>
    cases fields with
    | nil => simp at hn
    | cons f fields =>
      have hn' : n ≤ fields.length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hn
      exact Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload f (frameFields fields tail))
        (ih fields hn')

noncomputable def Machine.frameField (n : ℕ) : Machine :=
  (Machine.dropFrameFields n).compose Machine.keepFrameContext

theorem Machine.runs_frameField (fields : List Word) (tail : Word) (n : ℕ) (hn : n < fields.length) :
    (Machine.frameField n).runs (frameFields fields tail) fields[n] := by
  have h := Machine.runs_dropFrameFields fields tail n hn.le
  rw [List.drop_eq_getElem_cons hn] at h
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_keepFrameContext fields[n]
    (frameFields (fields.drop (n+1)) tail))

noncomputable def Machine.frameOutputs : List Machine → Machine
  | [] => Machine.mapWord (fun _ => []) []
  | m :: ms => m.pairOutput (Machine.frameOutputs ms)

theorem Machine.runs_frameOutputs (input : Word) (ms : List Machine) (fields : List Word)
    (h : List.Forall₂ (fun m f => m.runs input f) ms fields) :
    (Machine.frameOutputs ms).runs input (frameFields fields) := by
  induction h with
  | nil =>
    have h := Machine.runs_mapWord (fun _ => []) [] input
    have he : input.flatMap (fun _ => ([] : Word)) = [] := by simp
    simpa only [frameOutputs,frameFields,List.foldr_nil,he,List.nil_append] using h
  | cons hx _ ih => exact Machine.runs_pairOutput _ _ _ _ _ hx ih

end WeightedECSS
