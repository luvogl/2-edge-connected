module

public import Solution.Ascending.ResetBandScores
public import Solution.Ascending.ResetPurchases
import Solution.Optimization.ResidueTest
import Solution.Machines.IndexedMinimum
import Solution.Machines.Conditional
import Solution.Machines.Composition
import Solution.Machines.FlagCounts
import Solution.Machines.NaturalComparison
import Solution.Machines.UnaryLookups
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Choose an empty reset class if one exists, otherwise minimize the exact
rational sum of the band scores over the represented residue classes. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace WeightedECSS
open Graph Graph.Climb

private theorem runs_constant (input output : Word) :
    (Machine.mapWord (fun _ => []) output).runs input output := by
  have h : input.flatMap (fun _ => ([] : Word)) = [] := by simp
  simpa only [h,List.nil_append] using Machine.runs_mapWord (fun _ => []) output input

private noncomputable def residueTerm : Machine :=
  let first := Machine.keepFrameContext
  let rest := Machine.takeFramePayload
  let residue := rest.compose first
  let values := rest.compose (rest.compose rest)
  let entry := (first.pairOutput values).compose Machine.ratWordAt
  let test := (residue.pairOutput first).compose (Machine.residueTest periodB)
  let none := Machine.mapWord (fun _ => []) (ratWord 0)
  (test.chooseQuery entry none).compose Machine.frameEntry

private theorem runs_residueTerm {n : ℕ} (q : Fin n → ℚ) (i : Fin n) (r : Fin periodB) :
    residueTerm.runs (frameWord (List.replicate i.val true) (frameWord (List.replicate r.val true)
      (frameWord (List.replicate n true) ((List.ofFn q).flatMap ratWord))))
      (batchEntryWord (ratWord (if i.val % periodB = r.val then q i else 0))) := by
  let I := List.replicate i.val true
  let R := List.replicate r.val true
  let N := List.replicate n true
  let values := (List.ofFn q).flatMap ratWord
  let U := frameWord N values
  let V := frameWord R U
  let W := frameWord I V
  have h₀ := Machine.runs_takeFramePayload I V
  have h₁ := Machine.runs_takeFramePayload R U
  have h₂ := Machine.runs_takeFramePayload N values
  have hi := Machine.runs_keepFrameContext I V
  have hr := Machine.runs_compose _ _ W _ _ h₀ (Machine.runs_keepFrameContext R U)
  have hv := Machine.runs_compose _ _ W _ _ h₀ (Machine.runs_compose _ _ _ _ _ h₁ h₂)
  have hlookup := Machine.runs_ratWordAt (List.ofFn q) [] i.val (by simp)
  simp only [List.append_nil,List.getElem_ofFn] at hlookup
  have hread := Machine.runs_compose _ _ W _ _ (Machine.runs_pairOutput _ _ W _ _ hi hv) hlookup
  have htest := Machine.runs_compose _ _ W _ _ (Machine.runs_pairOutput _ _ W _ _ hr hi)
    (Machine.runs_residueTest periodB i.val r.val (by norm_num [periodB]) r.isLt)
  apply Machine.runs_compose _ _ W (ratWord (if i.val % periodB = r.val then q i else 0)) _ _
    (by simpa only [batchEntryWord,frameWord,List.append_nil] using
      Machine.runs_frameEntry (ratWord (if i.val % periodB = r.val then q i else 0)))
  exact Machine.runs_chooseQuery _ _ _ htest
    (fun h => by simpa only [ite_eq_left (of_decide_eq_true h)] using hread)
    (fun h => by simpa only [ite_eq_right (of_decide_eq_false h)] using runs_constant W (ratWord 0))

private noncomputable def scoreResidue : Machine :=
  let n := Machine.takeFramePayload.compose Machine.keepFrameContext
  let terms := (n.pairOutput Machine.identityWord).compose (Machine.indexedBatch residueTerm)
  terms.compose Machine.sumRat

private theorem runs_scoreResidue {n : ℕ} (q : Fin n → ℚ) (r : Fin periodB) :
    scoreResidue.runs (frameWord (List.replicate r.val true)
      (frameWord (List.replicate n true) ((List.ofFn q).flatMap ratWord)))
      (ratWord (∑ i : Fin n, if i.val % periodB = r.val then q i else 0)) := by
  let v (i : Fin n) := if i.val % periodB = r.val then q i else 0
  let rows := List.ofFn v
  let R := List.replicate r.val true
  let N := List.replicate n true
  let values := (List.ofFn q).flatMap ratWord
  let W := frameWord R (frameWord N values)
  have hn := Machine.runs_compose _ _ W _ _ (Machine.runs_takeFramePayload R (frameWord N values))
    (Machine.runs_keepFrameContext N values)
  have hparam := Machine.runs_pairOutput _ _ W _ _ hn (Machine.runs_identityWord W)
  have h := Machine.runs_indexedBatch residueTerm n W (fun i => batchEntryWord (ratWord (v i)))
    (fun i => runs_residueTerm q i r)
  have he : (List.ofFn (fun i => batchEntryWord (ratWord (v i)))).flatten = wordBatch (rows.map ratWord) := by
    simp only [wordBatch,rows,List.map_ofFn,List.flatMap_def,Function.comp_def]
  rw [he] at h
  have hs := Machine.runs_sumRat rows
  have he' : rows.sum = ∑ i, v i := List.sum_ofFn
  rw [he'] at hs
  exact Machine.runs_compose _ _ W _ _ (Machine.runs_compose _ _ W _ _ hparam h) hs

private noncomputable def chooseResetResidue : Machine :=
  let count := Machine.keepFrameContext.compose Machine.countFlags
  let b := Machine.mapWord (fun _ => []) (natWord periodB)
  let short := (count.pairOutput b).compose Machine.lessNat
  let range := Machine.mapWord (fun _ => []) (List.replicate periodB true)
  let emit := Machine.keepFrameContext.compose Machine.countFlags
  let best := (range.pairOutput Machine.identityWord).compose (Machine.indexedMinimum scoreResidue emit)
  short.chooseQuery count best

private theorem runs_countUnary (n : ℕ) : Machine.countFlags.runs (List.replicate n true) (natWord n) := by
  simpa only [List.countP_replicate,id_eq,ite_true] using Machine.runs_countFlags (List.replicate n true)

private theorem runs_chooseResetResidue {n : ℕ} (q : Fin n → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ r : Fin periodB, (∀ s : Fin periodB,
      (∑ i : Fin n, if i.val % periodB = r.val then q i else 0) ≤
      ∑ i : Fin n, if i.val % periodB = s.val then q i else 0) ∧
      chooseResetResidue.runs (frameWord (List.replicate n true) ((List.ofFn q).flatMap ratWord)) (natWord r.val) := by
  let N := List.replicate n true
  let W := frameWord N ((List.ofFn q).flatMap ratWord)
  have hn := Machine.runs_compose _ _ W _ _ (Machine.runs_keepFrameContext N ((List.ofFn q).flatMap ratWord))
    (runs_countUnary n)
  have hshort := Machine.runs_compose _ _ W _ _
    (Machine.runs_pairOutput _ _ W _ _ hn (runs_constant W (natWord periodB)))
    (Machine.runs_lessNat n periodB)
  by_cases h : n < periodB
  · refine ⟨⟨n,h⟩,fun s => ?_,Machine.runs_chooseQuery _ _ _ hshort (fun _ => hn) (fun hf => ?_)⟩
    · have hskip (i : Fin n) : i.val % periodB ≠ n := ne_of_lt ((Nat.mod_le _ _).trans_lt i.isLt)
      simp only [ite_eq_right (hskip _),sum_const_zero]
      exact sum_nonneg fun i _ => by split <;> simp [hq]
    · simp [h] at hf
  · let Q (r : Fin periodB) := ∑ i : Fin n, if i.val % periodB = r.val then q i else 0
    let emit := Machine.keepFrameContext.compose Machine.countFlags
    have hor (r : Fin periodB) : emit.runs (frameWord (List.replicate r.val true) W) (natWord r.val) :=
      Machine.runs_compose _ _ _ _ _ (Machine.runs_keepFrameContext (List.replicate r.val true) W) (runs_countUnary _)
    obtain ⟨r,hr,hbest⟩ := Machine.runs_indexedMinimum scoreResidue emit (by norm_num [periodB]) W Q
      (fun r => natWord r.val) (runs_scoreResidue q) hor
    refine ⟨r,hr,Machine.runs_chooseQuery _ _ _ hshort (fun ht => ?_) (fun _ => ?_)⟩
    · simp [h] at ht
    · exact Machine.runs_compose _ _ W _ _ (Machine.runs_pairOutput _ _ W _ _
        (runs_constant W (List.replicate periodB true)) (Machine.runs_identityWord W)) hbest

/-- The selected residue controls every ready or early-stopped history. -/
theorem reset_selection : ∃ M : Machine, ∀ (G : Graph) (g d : Guide G) (p : Grid),
    let a : Climb G := ⟨d,p,realPoint g⟩
    a.valid → ∃ r < periodB,
      M.runs (graphWord G ++ guideWord g ++ guideWord d ++ p.word) (natWord r) ∧
      (∀ s < periodB, a.resetBound r ≤ a.resetBound s) ∧
      a.resetBound r ≤ G.dot d a.x / 10^58 ∧
      ∀ (t : Trace G) (n : ℕ), n ≤ p.count → t.residue = r → a.history t n →
        a.resetCost t n ≤ a.resetBound r := by
  refine ⟨Machine.readResetInput.compose (Machine.resetBandScores.compose chooseResetResidue),fun G g d p ha => ?_⟩
  let a : Climb G := ⟨d,p,realPoint g⟩
  let q (i : Fin p.count) := p.top i.val * ∑ e : E G, if p.top i.val/qGrid < d e then g e else 0
  have hq (i : Fin p.count) : 0 ≤ q i := by
    apply mul_nonneg (p.top_pos ha.2.2.1.1 i.val).le
    apply sum_nonneg
    intro e _
    split
    · have hnon : (0 : ℝ) ≤ (g e : ℝ) := (ha.1.2.2.2.1.1.1 e).1
      exact_mod_cast hnon
    · exact le_rfl
  obtain ⟨r,hmin,hout⟩ := runs_chooseResetResidue q hq
  have hread := Machine.runs_readResetInput G g d p ha.2.1 ha.2.2
  have hscore := Machine.runs_resetBandScores G g d p
  have hscore' : (List.ofFn fun i : Fin p.count => ratWord (q i)).flatten = (List.ofFn q).flatMap ratWord := by
    simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]
  change Machine.resetBandScores.runs _ (frameWord _ (List.ofFn (fun i => ratWord (q i))).flatten) at hscore
  rw [hscore'] at hscore
  have hbound (s : Fin periodB) : a.resetBound s.val =
      (12*(largeL : ℝ) / ((qGrid : ℝ)-1)) * ((∑ i : Fin p.count, if i.val % periodB = s.val then q i else 0 : ℚ) : ℝ) := by
    unfold resetBound
    simp only [sum_filter,Rat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i % periodB = s.val then
      12*(largeL : ℝ) * (a.p.top i : ℝ) * G.mass a.x (a.rest i) / ((qGrid : ℝ)-1) else 0),mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val % periodB = s.val
    · simp only [ite_eq_left h,q,Rat.cast_mul,Rat.cast_sum]
      have hm : (∑ e : E G, ((if p.top i.val/qGrid < d e then g e else 0 : ℚ) : ℝ)) = G.mass a.x (a.rest i.val) := by
        change _ = ∑ e ∈ (univ : Edges G).filter (fun e => p.top i.val/qGrid < d e), (g e : ℝ)
        rw [sum_filter]
        exact sum_congr rfl fun e _ => by split <;> simp_all
      rw [hm]
      change 12*(largeL : ℝ) * (p.top i.val : ℝ) * G.mass a.x (a.rest i.val) / ((qGrid : ℝ)-1) = _
      ring
    · simp only [ite_eq_right h,Rat.cast_zero,mul_zero]
  have hmin' (s : ℕ) (hs : s < periodB) : a.resetBound r.val ≤ a.resetBound s := by
    have hh := hmin ⟨s,hs⟩
    rw [hbound r,show a.resetBound s = a.resetBound (⟨s,hs⟩ : Fin periodB).val from rfl,hbound]
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast hh)
    exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast qGrid_gt_one.le))
  refine ⟨r.val,r.isLt,Machine.runs_compose _ _ _ _ _ hread (Machine.runs_compose _ _ _ _ _ hscore hout),
    hmin',a.resetBound_min_le ha r.val hmin',?_⟩
  intro t n hn hres hhist
  rw [← hres]
  exact a.reset_prefix_cost ha hn hhist

theorem reset_cost : ∃ M : Machine, ∀ (G : Graph) (g d : Guide G) (p : Grid),
    let a : Climb G := ⟨d,p,realPoint g⟩
    a.valid → ∃ r < periodB,
      M.runs (graphWord G ++ guideWord g ++ guideWord d ++ p.word) (natWord r) ∧
      a.resetBound r ≤ G.dot d a.x / 10^58 ∧
      ∀ (t : Trace G) (n : ℕ), n ≤ p.count → t.residue = r → a.history t n →
        a.resetCost t n ≤ a.resetBound r := by
  obtain ⟨M,hM⟩ := reset_selection
  refine ⟨M,fun G g d p ha => ?_⟩
  obtain ⟨r,hr,hRun,_,hCost,hHist⟩ := hM G g d p ha
  exact ⟨r,hr,hRun,hCost,hHist⟩

end WeightedECSS
