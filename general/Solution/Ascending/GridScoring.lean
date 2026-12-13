module

public import Solution.Ascending.GridData
public import Solution.Graph.ComponentCount
import Solution.Optimization.ResidueTest
import Solution.Machines.BinaryFields
import Solution.Machines.IndexedBatches
import Solution.Machines.FrameOperations
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Score a phase using exact rational pending mass and the number of
components at every lower band threshold. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

noncomputable def Machine.gridScaleAt (offset : ℕ) : Machine :=
  let exponent := (Machine.frameField 0).compose (Machine.unaryLengthAffine 1 offset)
  ((Machine.frameField 5).pairOutput (exponent.compose (Machine.unaryPowerRat qGrid))).compose
    Machine.multiplyRat

theorem Machine.runs_gridScaleAt (G : Graph) (g d : Guide G) (field : Word) (i offset : ℕ) :
    (Machine.gridScaleAt offset).runs (frameWord (List.replicate i true) (frameWord field (gridData G g d)))
      (ratWord (G.phaseScale (i+offset))) := by
  let fields := List.replicate i true :: field :: gridDataFields G g d
  let w := frameFields fields
  have hi : (Machine.frameField 0).runs w (List.replicate i true) :=
    Machine.runs_frameField fields [] 0 (by simp [fields])
  have hbase : (Machine.frameField 5).runs w (ratWord (G.phaseScale 0)) :=
    Machine.runs_frameField fields [] 5 (by simp [fields,gridDataFields])
  have hlen := Machine.runs_unaryLengthAffine 1 offset (List.replicate i true)
  simp only [List.length_replicate,mul_one] at hlen
  have hpow := Machine.runs_unaryPowerRat qGrid (List.replicate (i+offset) true)
  rw [List.length_replicate] at hpow
  have he := Machine.runs_compose _ _ w _ _ (Machine.runs_compose _ _ w _ _ hi hlen) hpow
  have hs := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hbase he)
    (Machine.runs_multiplyRat (G.phaseScale 0) (qGrid^(i+offset)))
  rw [← G.phaseScale_as_power (i+offset)] at hs
  exact hs

noncomputable def Machine.phaseThreshold (offset : ℕ) : Machine :=
  ((Machine.frameField 1).pairOutput (Machine.gridScaleAt offset)).compose Machine.multiplyRat

theorem Machine.runs_phaseThreshold (G : Graph) (g d : Guide G) (b : ℚ) (i offset : ℕ) :
    (Machine.phaseThreshold offset).runs (frameWord (List.replicate i true) (frameWord (ratWord b) (gridData G g d)))
      (ratWord (b*G.phaseScale (i+offset))) := by
  let fields := List.replicate i true :: ratWord b :: gridDataFields G g d
  let w := frameFields fields
  have hb : (Machine.frameField 1).runs w (ratWord b) :=
    Machine.runs_frameField fields [] 1 (by simp [fields])
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hb
    (Machine.runs_gridScaleAt G g d (ratWord b) i offset))
    (Machine.runs_multiplyRat b (G.phaseScale (i+offset)))

noncomputable def Machine.phaseProcessed (offset : ℕ) : Machine :=
  ((Machine.frameField 2).pairOutput ((Machine.phaseThreshold offset).pairOutput (Machine.frameField 8))).compose
    Machine.guideThresholdMask

theorem Machine.runs_phaseProcessed (G : Graph) (g d : Guide G) (b : ℚ) (i offset : ℕ) :
    (Machine.phaseProcessed offset).runs (frameWord (List.replicate i true) (frameWord (ratWord b) (gridData G g d)))
      (setWord ((univ : Edges G).filter (fun e => d e ≤ b*G.phaseScale (i+offset)))) := by
  let fields := List.replicate i true :: ratWord b :: gridDataFields G g d
  let w := frameFields fields
  have hm : (Machine.frameField 2).runs w (List.replicate G.m true) :=
    Machine.runs_frameField fields [] 2 (by simp [fields,gridDataFields])
  have hd : (Machine.frameField 8).runs w (guideWord d) :=
    Machine.runs_frameField fields [] 8 (by simp [fields,gridDataFields])
  have ht := Machine.runs_phaseThreshold G g d b i offset
  exact Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hm
    (Machine.runs_pairOutput _ _ w _ _ ht hd)) (Machine.runs_guideThresholdMask d _)

private theorem runs_flipMask {G : Graph} (A : Edges G) :
    (Machine.mapWord (fun b => [!b]) []).runs (setWord A) (setWord (univ \ A)) := by
  have h := Machine.runs_mapWord (fun b => [!b]) [] (setWord A)
  have hm (w : Word) : w.flatMap (fun b => [!b]) = w.map (fun b => !b) := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih]
  have he : (setWord A).flatMap (fun b => [!b]) ++ [] = setWord (univ \ A) := by
    simp only [List.append_nil,hm,setWord,List.map_ofFn,Function.comp_def,mem_sdiff,mem_univ,true_and]
    apply congrArg List.ofFn
    funext e
    by_cases h : e ∈ A <;> simp [h]
  rwa [he] at h

private noncomputable def phaseBandScore : Machine :=
  let processed := Machine.phaseProcessed 0
  let pending := processed.compose (Machine.mapWord (fun b => [!b]) [])
  let mass := (pending.pairOutput (Machine.frameField 7)).compose Machine.maskedGuideSum
  let parts := ((Machine.frameField 6).concatOutput processed).compose Machine.markedComponentCount
  let rank := parts.compose (Machine.dropBit.compose Machine.unaryRat)
  let delta := (mass.pairOutput rank).compose Machine.subtractRat
  let upper := Machine.phaseThreshold 1
  ((upper.pairOutput delta).compose Machine.multiplyRat).compose Machine.frameEntry

@[expose] def Graph.phaseDeficit (G : Graph) (g d : Guide G) (b : ℚ) (i : ℕ) : ℚ :=
  let A := (univ : Edges G).filter (fun e => d e ≤ b*G.phaseScale i)
  (b*G.phaseScale (i+1)) * (G.cost g (univ \ A) - (((G.components A).card - 1 : ℕ) : ℚ))

private theorem runs_phaseBandScore (G : Graph) (hn : 0 < G.n) (g d : Guide G) (b : ℚ) (i : ℕ) :
    phaseBandScore.runs (frameWord (List.replicate i true) (frameWord (ratWord b) (gridData G g d)))
      (batchEntryWord (ratWord (G.phaseDeficit g d b i))) := by
  let fields := List.replicate i true :: ratWord b :: gridDataFields G g d
  let w := frameFields fields
  let A := (univ : Edges G).filter (fun e => d e ≤ b*G.phaseScale i)
  let n := (G.components A).card
  have hg : (Machine.frameField 7).runs w (guideWord g) :=
    Machine.runs_frameField fields [] 7 (by simp [fields,gridDataFields])
  have hgraph : (Machine.frameField 6).runs w (graphWord G) :=
    Machine.runs_frameField fields [] 6 (by simp [fields,gridDataFields])
  have hmask := Machine.runs_phaseProcessed G g d b i 0
  simp only [Nat.add_zero] at hmask
  have hpending := Machine.runs_compose _ _ w _ _ hmask (runs_flipMask A)
  have hmass := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hpending hg)
    (Machine.runs_maskedGuideSum g (univ \ A))
  have hparts := Machine.runs_compose _ _ w _ _ (Machine.runs_concatOutput _ _ w _ _ hgraph hmask)
    (Machine.runs_markedComponentCount G A)
  have hpos : 0 < n := card_pos.mpr ⟨G.component A ⟨0,hn⟩,(G.mem_components_iff _ _).mpr ⟨⟨0,hn⟩,rfl⟩⟩
  have hdrop := Machine.runs_dropBit true (List.replicate (n-1) true)
  have he : true :: List.replicate (n-1) true = List.replicate n true := by
    rw [← List.replicate_succ,Nat.sub_add_cancel hpos]
  rw [he] at hdrop
  have hrank := Machine.runs_compose _ _ w _ _ hparts
    (Machine.runs_compose _ _ _ _ _ hdrop (Machine.runs_unaryRat (n-1)))
  have hδ := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hmass hrank)
    (Machine.runs_subtractRat (G.cost g (univ \ A)) (n-1 : ℕ))
  have hup := Machine.runs_phaseThreshold G g d b i 1
  have hterm := Machine.runs_compose _ _ w _ _ (Machine.runs_pairOutput _ _ w _ _ hup hδ)
    (Machine.runs_multiplyRat (b*G.phaseScale (i+1)) (G.cost g (univ \ A) - (n-1 : ℕ)))
  change Machine.runs _ w (ratWord (G.phaseDeficit g d b i)) at hterm
  exact Machine.runs_compose _ _ w _ _ hterm (by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry (ratWord (G.phaseDeficit g d b i)))

noncomputable def Machine.gridPhaseScore : Machine :=
  ((Machine.frameField 2).pairOutput Machine.identityWord).compose
    ((Machine.indexedBatch phaseBandScore).compose Machine.sumRat)

theorem Machine.runs_gridPhaseScore (G : Graph) (hn : 0 < G.n) (g d : Guide G) (b : ℚ) :
    Machine.gridPhaseScore.runs (frameWord (ratWord b) (gridData G g d))
      (ratWord (∑ i ∈ range G.phaseBandCount, G.phaseDeficit g d b i)) := by
  let fields := ratWord b :: gridDataFields G g d
  let w := frameFields fields
  let v (i : Fin G.phaseBandCount) := G.phaseDeficit g d b i.val
  let rows := List.ofFn v
  have hn' : (Machine.frameField 2).runs w (List.replicate G.phaseBandCount true) :=
    Machine.runs_frameField fields [] 2 (by simp [fields,gridDataFields])
  have hp := Machine.runs_pairOutput _ _ w _ _ hn' (Machine.runs_identityWord w)
  have ht := Machine.runs_indexedBatch phaseBandScore G.phaseBandCount w
    (fun i => batchEntryWord (ratWord (v i))) (fun i => runs_phaseBandScore G hn g d b i.val)
  have he : (List.ofFn (fun i => batchEntryWord (ratWord (v i)))).flatten = wordBatch (rows.map ratWord) := by
    simp only [wordBatch,rows,List.map_ofFn,List.flatMap_def,Function.comp_def]
  rw [he] at ht
  have hs := Machine.runs_sumRat rows
  have hsum : rows.sum = ∑ i ∈ range G.phaseBandCount, G.phaseDeficit g d b i := by
    rw [show rows = List.ofFn v from rfl,List.sum_ofFn,show (∑ i, v i) = ∑ i : Fin G.phaseBandCount, G.phaseDeficit g d b i.val from rfl,
      Fin.sum_univ_eq_sum_range]
  rw [hsum] at hs
  exact Machine.runs_compose _ _ w _ _ hp (Machine.runs_compose _ _ _ _ _ ht hs)

theorem Graph.phaseDeficit_sum_eq (G : Graph) (g d : Guide G) (b : ℚ) :
    ((∑ i ∈ range G.phaseBandCount, G.phaseDeficit g d b i : ℚ) : ℝ) =
      phaseExcess (G.priceExcess d (realPoint g)) (qGrid : ℝ) (G.phaseScale 0 : ℝ) G.phaseBandCount (b : ℝ) := by
  rw [Rat.cast_sum,phaseExcess]
  apply sum_congr rfl
  intro i _
  have hsc : (G.phaseScale i : ℝ) = (G.phaseScale 0 : ℝ)*(qGrid : ℝ)^i := by
    rw [← Rat.cast_pow,← Rat.cast_mul,← G.phaseScale_as_power i]
  rw [← hsc]
  let A := (univ : Edges G).filter (fun e => d e ≤ b*G.phaseScale i)
  have hA : A = (univ : Edges G).filter (fun e => (d e : ℝ) ≤ (b : ℝ)*(G.phaseScale i : ℝ)) := by
    ext e
    simp only [A,mem_filter,← Rat.cast_mul,Rat.cast_le]
  have hR : univ \ A = (univ : Edges G).filter (fun e => (b : ℝ)*(G.phaseScale i : ℝ) < (d e : ℝ)) := by
    ext e
    simp only [hA,mem_sdiff,mem_filter,mem_univ,true_and,not_le]
  have hc : (G.cost g (univ \ A) : ℝ) = G.mass (realPoint g) (univ \ A) := by
    simp only [Graph.cost,Graph.mass,realPoint,Rat.cast_sum]
  unfold Graph.phaseDeficit Graph.priceExcess
  change ((b*G.phaseScale (i+1) * (G.cost g (univ \ A) - (((G.components A).card-1 : ℕ) : ℚ)) : ℚ) : ℝ) = _
  push_cast
  rw [G.phaseScale_succ,Rat.cast_mul,hc,hR,hA]
  ring

end WeightedECSS
