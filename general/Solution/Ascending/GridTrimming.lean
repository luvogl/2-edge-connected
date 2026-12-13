module

public import Solution.Ascending.GridScoring
import Solution.Machines.MaskExtremes
import Solution.Optimization.ResidueTest
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.BitFolds
import Solution.Machines.FlagCounts
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryArithmetic
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Trim the full geometric range to its first and last occupied bands
and encode the resulting grid. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private noncomputable def occupiedBandBit : Machine :=
  ((Machine.phaseProcessed 1).pairOutput (Machine.phaseProcessed 0)).compose
    ((Machine.zipMasks (fun a b => a && !b)).compose Machine.anyBit)

private theorem runs_occupiedBandBit (G : Graph) (g d : Guide G) (b : ℚ) (i : ℕ) :
    occupiedBandBit.runs (frameWord (List.replicate i true) (frameWord (ratWord b) (gridData G g d)))
      [decide ((G.phaseBand d b i).Nonempty)] := by
  let P := (univ : Edges G).filter (fun e => d e ≤ b*G.phaseScale (i+1))
  let Q := (univ : Edges G).filter (fun e => d e ≤ b*G.phaseScale i)
  let w := frameWord (List.replicate i true) (frameWord (ratWord b) (gridData G g d))
  have hP := Machine.runs_phaseProcessed G g d b i 1
  have hQ := Machine.runs_phaseProcessed G g d b i 0
  simp only [Nat.add_zero] at hQ
  have hzip := Machine.runs_zipMasks (fun a b => a && !b) (setWord P) (setWord Q) (by simp [setWord])
  have he : List.zipWith (fun a b => a && !b) (setWord P) (setWord Q) = setWord (G.phaseBand d b i) := by
    apply List.ext_getElem
    · simp [setWord]
    · intro j _ hj
      have hj' : j < G.m := by simpa [setWord] using hj
      simp only [List.getElem_zipWith,setWord,List.getElem_ofFn,phaseBand,P,Q,mem_filter,mem_univ,true_and]
      let e : E G := ⟨j,hj'⟩
      change (decide (d e ≤ b*G.phaseScale (i+1)) && !decide (d e ≤ b*G.phaseScale i)) =
        decide (b*G.phaseScale i < d e ∧ d e ≤ b*G.phaseScale (i+1))
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,not_le,and_comm]
  rw [he] at hzip
  have ha := Machine.runs_anyBit (setWord (G.phaseBand d b i))
  have hb : (setWord (G.phaseBand d b i)).any id = decide ((G.phaseBand d b i).Nonempty) := by
    apply Bool.eq_iff_iff.mpr
    simp only [setWord,List.any_eq_true,List.mem_ofFn,decide_eq_true_eq,id_eq]
    exact ⟨fun ⟨_,⟨e,he⟩,h⟩ => ⟨e,of_decide_eq_true (he.trans h)⟩,
      fun ⟨e,he⟩ => ⟨true,⟨e,decide_eq_true he⟩,rfl⟩⟩
  rw [hb] at ha
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hP hQ)
    (Machine.runs_compose _ _ _ _ _ hzip ha)

@[expose] def Graph.occupiedBands (G : Graph) (d : Guide G) (b : ℚ) : Finset (Fin G.phaseBandCount) :=
  univ.filter (fun i => (G.phaseBand d b i.val).Nonempty)

noncomputable def Machine.gridOccupied : Machine :=
  ((Machine.frameField 2).pairOutput Machine.identityWord).compose (Machine.indexedBatch occupiedBandBit)

theorem Machine.runs_gridOccupied (G : Graph) (g d : Guide G) (b : ℚ) :
    Machine.gridOccupied.runs (frameWord (ratWord b) (gridData G g d)) (setWord (G.occupiedBands d b)) := by
  let fields := ratWord b :: gridDataFields G g d
  let w := frameFields fields
  have hn : (Machine.frameField 2).runs w (List.replicate G.phaseBandCount true) :=
    Machine.runs_frameField fields [] 2 (by simp [fields,gridDataFields])
  have h := Machine.runs_indexedBatch occupiedBandBit G.phaseBandCount w
    (fun i => [decide ((G.phaseBand d b i.val).Nonempty)]) (fun i => runs_occupiedBandBit G g d b i.val)
  rw [flatten_ofFn_singleton] at h
  have he : (List.ofFn fun i : Fin G.phaseBandCount => decide ((G.phaseBand d b i.val).Nonempty)) =
      setWord (G.occupiedBands d b) := by
    simp only [setWord,Graph.occupiedBands,mem_filter,mem_univ,true_and]
  rw [he] at h
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_identityWord w)) h

private noncomputable def gridExtrema : Machine :=
  (Machine.gridOccupied.compose (Machine.maskExtremum false)).pairOutput
    (Machine.gridOccupied.compose (Machine.maskExtremum true))

private noncomputable def encodeTrimmedGrid : Machine :=
  let lo := Machine.keepFrameContext.compose Machine.keepFrameContext
  let hi := Machine.keepFrameContext.compose Machine.takeFramePayload
  let comma := (lo.pairOutput hi).compose Machine.trimSuffix
  let count := (comma.compose (Machine.unaryLengthAffine 1 1)).compose Machine.countFlags
  let b := Machine.frameField 1
  let radius := Machine.frameField 4
  let first := ((lo.compose Machine.unaryRat).pairOutput (radius.compose Machine.unaryRat)).compose Machine.subtractRat
  b.concatOutput (first.concatOutput count)

private theorem runs_encodeTrimmedGrid (G : Graph) (g d : Guide G) (b : ℚ) (lo hi : ℕ) (h : lo ≤ hi) :
    encodeTrimmedGrid.runs (frameWord (frameWord (List.replicate lo true) (List.replicate hi true))
      (frameWord (ratWord b) (gridData G g d))) (G.trimmedGridAt b lo hi).word := by
  let L := List.replicate lo true
  let H := List.replicate hi true
  let span := List.replicate (hi-lo) true
  let width := frameWord L H
  let ctx := frameWord (ratWord b) (gridData G g d)
  let fields := width :: ratWord b :: gridDataFields G g d
  let w := frameFields fields
  have hW := Machine.runs_keepFrameContext width ctx
  have hL := Machine.runs_compose _ _ w _ _ hW (Machine.runs_keepFrameContext L H)
  have hH := Machine.runs_compose _ _ w _ _ hW (Machine.runs_takeFramePayload L H)
  have hb : (Machine.frameField 1).runs w (ratWord b) := Machine.runs_frameField fields [] 1 (by simp [fields])
  have hR : (Machine.frameField 4).runs w (List.replicate G.phaseRadius true) :=
    Machine.runs_frameField fields [] 4 (by simp [fields,gridDataFields])
  have hd := Machine.runs_trimSuffix L span L rfl
  have he : span ++ L = H := by simp only [span,L,H,← List.replicate_add,Nat.sub_add_cancel h]
  rw [he] at hd
  have hs := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hL hH) hd
  have hlen := Machine.runs_unaryLengthAffine 1 1 span
  simp only [span,List.length_replicate,mul_one] at hlen
  have hc := Machine.runs_countFlags (List.replicate (hi-lo+1) true)
  simp only [List.countP_replicate,id_eq,ite_true] at hc
  have hcount := Machine.runs_compose _ _ w _ _ (Machine.runs_compose _ _ w _ _ hs hlen) hc
  have hl := Machine.runs_compose _ _ w _ _ hL (Machine.runs_unaryRat lo)
  have hr := Machine.runs_compose _ _ w _ _ hR (Machine.runs_unaryRat G.phaseRadius)
  have hf := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hl hr)
    (Machine.runs_subtractRat lo G.phaseRadius)
  have heq : ((lo : ℚ) - G.phaseRadius) = (((lo : ℤ) - G.phaseRadius : ℤ) : ℚ) := by push_cast; rfl
  rw [heq] at hf
  simpa only [encodeTrimmedGrid,Grid.word,trimmedGridAt,List.append_assoc,w,fields,width,L,H,gridData,
    frameFields,List.foldr_cons] using
    Machine.runs_concatOutput _ _ w _ _ hb (Machine.runs_concatOutput _ _ w _ _ hf hcount)

noncomputable def Machine.trimGrid : Machine :=
  (gridExtrema.pairOutput Machine.identityWord).compose encodeTrimmedGrid

theorem Machine.runs_trimGrid (G : Graph) (g d : Guide G) (hx : G.context (realPoint g)) (hd : G.admissible d)
    {b : ℚ} (hb : b ∈ G.phaseBreakpoints d G.phaseScales) :
    ∃ p : Grid, p.phase = b ∧ G.grid d p ∧ Machine.trimGrid.runs (frameWord (ratWord b) (gridData G g d)) p.word ∧
      ∃ offset : ℕ, offset+p.count ≤ G.phaseBandCount ∧ ∀ i < p.count, p.top i = b*G.phaseScale (offset+i+1) := by
  obtain ⟨hlo,hhi,_⟩ := G.phaseBreakpoints_mem hb
  let A := G.occupiedBands d b
  have ha : A.Nonempty := by
    obtain ⟨i,hi⟩ := G.phase_band_nonempty hx hd hlo hhi
    exact ⟨⟨i,mem_range.mp (mem_filter.mp hi).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
  obtain ⟨lo,hL,hmin,hML⟩ := Machine.runs_maskExtremum false A ha
  obtain ⟨hi,hH,hmax,hMH⟩ := Machine.runs_maskExtremum true A ha
  have hcount : lo.val ≤ hi.val := hmin hi hH
  have hocc := Machine.runs_gridOccupied G g d b
  have hA := Machine.runs_compose _ _ _ _ _ hocc hML
  have hB := Machine.runs_compose _ _ _ _ _ hocc hMH
  let p := G.trimmedGridAt b lo.val hi.val
  obtain ⟨hbands,hoff,htop⟩ := G.trimmed_bands_at hd hlo hhi (mem_filter.mp hL).2 (mem_filter.mp hH).2 hi.isLt
    (fun i hi hB => by
      let v : Fin G.phaseBandCount := ⟨i,hi⟩
      have hv : v ∈ A := mem_filter.mpr ⟨mem_univ _,hB⟩
      exact ⟨hmin v hv,hmax v hv⟩)
  have hG := G.grid_of_breakpoint hd hb (show p.phase = b from rfl) hbands htop
  exact ⟨p,rfl,hG,Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _ hA hB) (Machine.runs_identityWord _))
    (runs_encodeTrimmedGrid G g d b lo.val hi.val hcount),lo.val,hoff,htop⟩

end WeightedECSS
