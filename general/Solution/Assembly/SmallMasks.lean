module

public import Solution.Machines.WordQueries
import Solution.Machines.MaskOperations
import Solution.Machines.RecordProducts
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Solution.Machines.FlagCounts
import Solution.Ascending.EligibilityEncoding
import Mathlib.Tactic

/-! Enumerate masks with at most a fixed number of marked labels.
Repeated masks are harmless and keep the enumeration uniform. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly

@[expose] def growMasks {m : ℕ} (S : Finset (Fin m)) : List (Finset (Fin m)) :=
  S :: List.ofFn fun e : Fin m => insert e S

@[expose] def smallMasks (m : ℕ) : ℕ → List (Finset (Fin m))
  | 0 => [∅]
  | k+1 => (smallMasks m k).flatMap growMasks

lemma mem_smallMasks {m k : ℕ} {S : Finset (Fin m)} : S ∈ smallMasks m k ↔ S.card ≤ k := by
  induction k generalizing S with
  | zero => simp [smallMasks]
  | succ k ih =>
    rw [smallMasks,List.mem_flatMap]
    refine ⟨?_,?_⟩
    · rintro ⟨U,hU,hS⟩
      have h := ih.mp hU
      rcases List.mem_cons.mp hS with rfl | hI
      · exact h.trans (Nat.le_succ _)
      · obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hI
        exact (card_insert_le _ _).trans (Nat.add_le_add_right h _)
    · intro h
      by_cases hLe : S.card ≤ k
      · exact ⟨S,ih.mpr hLe,List.mem_cons_self⟩
      · have hN : S.Nonempty := card_pos.mp (by omega)
        obtain ⟨e,he⟩ := hN
        have hI : insert e (S.erase e) = S := insert_erase he
        have hC := card_erase_add_one he
        exact ⟨S.erase e,ih.mpr (by omega),List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨e,hI⟩)⟩

private abbrev Mask := (n : ℕ) × Finset (Fin n)

@[reducible] private def maskWord (x : Mask) : Word := setWord x.2

private abbrev AddJob := (x : Mask) × Fin x.1

@[reducible] private def addJob (r : AddJob) : Word :=
  frameWord (List.replicate r.2.val true) (maskWord r.1)

private def insertQuery : WordQuery addJob (fun r => setWord (insert r.2 r.1.2)) :=
  (WordQuery.id addJob).mapOutput Machine.insertMaskBit (fun r => Machine.runs_insertMaskBit r.1.2 r.2)

private def growQuery : WordQuery maskWord (fun x => wordBatch ((growMasks x.2).map setWord)) :=
  let raw := WordQuery.id maskWord
  let next := (raw.maskWidth.pair raw).indexedFramed (dataWord := maskWord)
    (entry := fun x i => setWord (insert i x.2)) insertQuery
  (raw.frame.append next).castOutput fun x => by
    simp only [growMasks,List.map_cons,List.map_ofFn,Function.comp_def,wordBatch,List.flatMap_cons]

def enumerateSmallMasks (k : ℕ) : WordQuery (fun m => List.replicate m true)
    (fun m => wordBatch ((smallMasks m k).map setWord)) :=
  match k with
  | 0 =>
    let empty : WordQuery (fun m => List.replicate m true)
        (fun m => setWord (∅ : Finset (Fin m))) :=
      (WordQuery.id (fun m => List.replicate m true)).mapOutput (Machine.mapWord (fun _ => [false]) [])
        (fun m => by simpa [List.flatMap_replicate,setWord] using Machine.runs_mapWord (fun _ => [false]) [] (List.replicate m true))
    empty.frame.castOutput (fun m => by simp [smallMasks,wordBatch])
  | k+1 =>
    let prior := (WordQuery.const (fun m => List.replicate m true) []).pair (enumerateSmallMasks k)
    let step := Machine.keepFrameContext.compose growQuery.machine
    prior.mapOutput (Machine.mapSharedRecords step) fun m => by
      have h := Machine.runs_mapSharedRecords step [] (smallMasks m k) setWord
        (fun S => wordBatch ((growMasks S).map setWord)) (fun S _ =>
          Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (setWord S) []) (growQuery.runs ⟨m,S⟩))
      simpa only [smallMasks,List.map_flatMap,wordBatch,List.flatMap_assoc,Function.comp_def] using h

end WeightedECSS.Assembly
