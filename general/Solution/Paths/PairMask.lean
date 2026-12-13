module

public import Solution.Paths.PairParity
public import Solution.Machines.FrameFields
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedBatches
import Solution.Machines.UnaryArithmetic
import Solution.Machines.UnaryLookups

/-! Read the selected pair starts from an occupancy mask with a trailing position. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

@[expose] def natMask (width : ℕ) (S : Finset ℕ) : Finset (Fin width) := univ.filter fun i => i.val ∈ S

private theorem take_natMask (w k : ℕ) (hk : k ≤ w) (S : Finset ℕ) :
    (setWord (natMask w S)).take k = (List.range' 0 k).map (fun i => decide (i ∈ S)) := by
  apply List.ext_getElem
  · simp [setWord,hk]
  · intro i hi hj
    simp only [List.getElem_take,setWord,List.getElem_ofFn,natMask,mem_filter,mem_univ,true_and,
      List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]

private noncomputable def pairMaskBit : Machine :=
  let i := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let next := i.compose (Machine.unaryLengthAffine 1 1)
  let present := Machine.bitAt
  let nextPresent := (next.pairOutput rest).compose Machine.bitAt
  let evenBefore := Machine.takeCountedPrefix.compose (Machine.foldBits appendPairParity (fun b => !b) false)
  present.andQuery (nextPresent.andQuery evenBefore)

private theorem runs_pairMaskBit (w n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) (i : Fin w) :
    pairMaskBit.runs (frameWord (List.replicate i.val true) (setWord (natMask (w+1) S)))
      [decide (i.val ∈ pairStarts S 0 n)] := by
  let bits := setWord (natMask (w+1) S)
  let ix := List.replicate i.val true
  let x := frameWord ix bits
  have hlen : bits.length = w+1 := by simp [bits,setWord]
  have hi := Machine.runs_keepFrameContext ix bits
  have hb := Machine.runs_takeFramePayload ix bits
  have hn := Machine.runs_unaryLengthAffine 1 1 ix
  simp only [ix,List.length_replicate,Nat.mul_one] at hn
  have hnext := Machine.runs_compose _ _ _ _ _ hi hn
  have h0 := Machine.runs_bitAt bits i.val (by rw [hlen]; omega)
  have h1 := Machine.runs_bitAt bits (i.val+1) (by rw [hlen]; omega)
  have val (k : ℕ) (hk : k < bits.length) : bits[k] = decide (k ∈ S) := by
    simp only [bits,setWord,List.getElem_ofFn,natMask,mem_filter,mem_univ,true_and]
  rw [val] at h0 h1
  have h1' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ x _ _ hnext hb) h1
  have hpre := Machine.runs_takeCountedPrefix (bits.take i.val) (bits.drop i.val)
  rw [List.take_append_drop,List.length_take,hlen,min_eq_left (by omega : i.val ≤ w+1)] at hpre
  have hpar := Machine.runs_foldBits appendPairParity (fun b => !b) false (bits.take i.val)
  change (Machine.foldBits appendPairParity (fun b => !b) false).runs (bits.take i.val)
    [!(List.foldl appendPairParity false (bits.take i.val))] at hpar
  have hparP : List.foldl appendPairParity false (bits.take i.val) = prefixPairParity S 0 i.val := by
    rw [show bits.take i.val = _ from take_natMask (w+1) i.val (by omega) S]
    simp only [prefixPairParity,Nat.sub_zero]
  rw [hparP] at hpar
  have hp := Machine.runs_compose _ _ _ _ _ hpre hpar
  have h := Machine.runs_andQuery _ _ h0 (Machine.runs_andQuery _ _ h1' hp)
  have heq : (decide (i.val ∈ S) && (decide (i.val+1 ∈ S) && !(prefixPairParity S 0 i.val))) =
      decide (i.val ∈ pairStarts S 0 n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',mem_pairStarts_iff,Nat.zero_le,Nat.zero_add,true_and]
    exact ⟨fun h => ⟨mem_range.mp (hS h.2.1),h.1,h.2.1,h.2.2⟩,fun h => ⟨h.2.1,h.2.2⟩⟩
  rwa [heq] at h

noncomputable def Machine.pairMask : Machine := Machine.indexedBatch pairMaskBit

theorem Machine.runs_pairMask (w n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    Machine.pairMask.runs (frameWord (List.replicate w true) (setWord (natMask (w+1) S)))
      (setWord (natMask w (pairStarts S 0 n))) := by
  have h := Machine.runs_indexedBatch pairMaskBit w (setWord (natMask (w+1) S))
    (fun i => [decide (i.val ∈ pairStarts S 0 n)]) (runs_pairMaskBit w n S hS)
  rw [flatten_ofFn_singleton] at h
  simpa only [Machine.pairMask,setWord,natMask,mem_filter,mem_univ,true_and] using h

end WeightedECSS
