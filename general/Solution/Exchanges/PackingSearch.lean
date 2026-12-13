module

public import Solution.Exchanges.InitialPacking
public import Solution.Exchanges.SearchStep
import Solution.Machines.Composition
import Solution.Machines.GraphHeader
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordFolds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Terminate the potential descent in a number of steps linear in the vertex count. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private theorem epsilon_pos {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100) : 0 < epsilon h :=
  epsilon_eq_square h ▸ (by have := smallA_pos hh hh'; positivity : 0 < (smallA h)^2/100)

@[expose] def rationalTolerance (a : PackingInput) (h : ℚ) : ℚ :=
  (epsilon h / 2 * rationalSpend a.G a.g) / a.G.n

theorem rationalTolerance_cast (a : PackingInput) (h : ℚ) :
    (rationalTolerance a h : ℝ) = a.G.tolerance h (realPoint a.g) := by
  simp only [rationalTolerance,Graph.tolerance,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,rationalSpend_cast]
  have hn : (0 : ℝ) < a.G.n := by exact_mod_cast a.r.pos
  field_simp

private def packingVertices : WordQuery PackingInput.word (fun a => List.replicate a.G.n true) :=
  PackingInput.graph.mapOutput Machine.takeUnaryPrefix fun a => by
    simpa only [graphWord,List.append_assoc,List.singleton_append,List.cons_append] using Machine.runs_takeUnaryPrefix a.G.n _

private def toleranceQuery (h : ℚ) : WordQuery PackingInput.word (fun a => ratWord (rationalTolerance a h)) :=
  let n := packingVertices.natValue.ratNaturals
  let c := WordQuery.const PackingInput.word (ratWord (epsilon h/2))
  ((c.mulRat PackingInput.spend).pair n).mapOutput Machine.divideRat fun a =>
    Machine.runs_divideRat _ _ (by
      have hpos : (0 : ℚ) < a.G.n := by exact_mod_cast a.r.pos
      exact hpos.ne')

private def searchFactor (h : ℚ) : ℕ := ⌈2*(2+nu h)/epsilon h⌉₊+1

private theorem searchBudget_sufficient (a : PackingInput) {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100)
    (hctx : a.G.context (realPoint a.g)) :
    (2+(nu h : ℝ))*a.G.z (realPoint a.g) <
      ((a.G.n*searchFactor h : ℕ) : ℝ)*(rationalTolerance a h : ℝ) := by
  have he : (0 : ℝ) < epsilon h := by exact_mod_cast epsilon_pos hh hh'
  have hn : (0 : ℝ) < a.G.n := by exact_mod_cast a.r.pos
  have ht : (2*(2+nu h)/epsilon h : ℚ) < searchFactor h := by
    refine (Nat.le_ceil _).trans_lt ?_
    unfold searchFactor
    push_cast
    linarith
  have hCast := (Rat.cast_lt (K := ℝ)).mpr ht
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast] at hCast
  have hScale := (div_lt_iff₀ he).mp hCast
  have hP := mul_lt_mul_of_pos_right hScale hctx.2.2.2.2
  rw [rationalTolerance_cast]
  push_cast
  unfold Graph.tolerance
  rw [mul_comm (a.G.n : ℝ),mul_assoc]
  have heq : (a.G.n : ℝ) * ((epsilon h : ℝ)*a.G.z (realPoint a.g)/(2*a.G.n)) =
      (epsilon h : ℝ)*a.G.z (realPoint a.g)/2 := by field_simp
  rw [heq]
  linarith only [hP]

private theorem stableTrace (a : PackingInput) (h : ℚ) (job : Word) (n : ℕ)
    (hRun : (Machine.searchStep h).runs (frameWord (a.G.arcsWord a.D) job) (a.G.arcsWord a.D)) :
    WidthPreservingWordFold (Machine.searchStep h) (a.G.arcsWord a.D) (List.replicate n job) (a.G.arcsWord a.D) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons hRun rfl ih

private theorem searchTrace (a : PackingInput) (h t : ℚ) (w : Mix (Arcs a.G)) (ht : 0 ≤ (t : ℝ))
    (hT : (t : ℝ) = a.G.tolerance h (realPoint a.g)) (hctx : a.G.context (realPoint a.g))
    (hw : a.G.dominated (realPoint a.g) a.r w) (hD : a.G.packing a.r a.D) (n : ℕ) :
    ∃ Y, WidthPreservingWordFold (Machine.searchStep h) (a.G.arcsWord a.D) (List.replicate n (searchJob a t w))
        (a.G.arcsWord Y) ∧ a.G.packing a.r Y ∧ a.G.potential h Y ≤ a.G.potential h a.D ∧
      (a.G.moveStable h (realPoint a.g) a.r w Y ∨ a.G.potential h Y ≤ a.G.potential h a.D - (n : ℝ)*t) := by
  induction n generalizing a with
  | zero => exact ⟨a.D,.nil _,hD,le_rfl,Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨Y,hRun,hY,hCase⟩ := Machine.runs_searchStep a h t w hctx hD hw hT
    rcases hCase with ⟨rfl,hStable⟩ | hLess
    · exact ⟨a.D,stableTrace a h (searchJob a t w) (n+1) hRun,hD,le_rfl,Or.inl hStable⟩
    · let b : PackingInput := ⟨a.G,a.g,a.r,Y⟩
      obtain ⟨Z,hTrace,hZ,hDec,hFinal⟩ := ih b w hT hctx hw hY
      have hStepWidth : (a.G.arcsWord Y).length = (a.G.arcsWord a.D).length := by simp only [arcsWord_width]
      have hMore : a.G.potential h Z ≤ a.G.potential h a.D := by
        change a.G.potential h Z ≤ a.G.potential h Y at hDec
        linarith only [hDec,hLess,ht]
      have hFinish : a.G.moveStable h (realPoint a.g) a.r w Z ∨
          a.G.potential h Z ≤ a.G.potential h a.D - ((n+1 : ℕ) : ℝ)*t := by
        rcases hFinal with hs | hb
        · exact Or.inl hs
        · refine Or.inr ?_
          change a.G.potential h Z ≤ a.G.potential h Y - (n : ℝ)*t at hb
          push_cast
          linarith only [hb,hLess]
      rw [List.replicate_succ]
      change WidthPreservingWordFold (Machine.searchStep h) (a.G.arcsWord Y)
        (List.replicate n (searchJob a t w)) (a.G.arcsWord Z) at hTrace
      exact ⟨Z,.cons hRun hStepWidth.symm hTrace,hZ,hMore,hFinish⟩

private def prepareSearch (h : ℚ) : Machine :=
  let a := Machine.keepFrameContext
  let table := Machine.takeFramePayload
  let count := (a.compose packingVertices.machine).compose (Machine.unaryLengthAffine (searchFactor h) 0)
  let t := a.compose (toleranceQuery h).machine
  let job := (a.compose PackingInput.prefixQuery.machine).pairOutput (t.pairOutput table)
  let jobs := (count.pairOutput (job.compose Machine.frameEntry)).compose Machine.repeatWord
  (a.compose PackingInput.arcs.machine).pairOutput jobs

private theorem runs_prepareSearch (a : PackingInput) (h : ℚ) (w : Mix (Arcs a.G)) :
    (prepareSearch h).runs (frameWord a.word (wordBatch (w.map (moveItem a.G))))
      (frameWord (a.G.arcsWord a.D) (wordBatch (List.replicate (a.G.n*searchFactor h)
        (searchJob a (rationalTolerance a h) w)))) := by
  let table := wordBatch (w.map (moveItem a.G))
  let input := frameWord a.word table
  let job := searchJob a (rationalTolerance a h) w
  have ha := Machine.runs_keepFrameContext a.word table
  have ht := Machine.runs_takeFramePayload a.word table
  have hD := Machine.runs_compose _ _ _ _ _ ha (PackingInput.arcs.runs a)
  have hN := Machine.runs_compose _ _ _ _ _ ha (packingVertices.runs a)
  have hc := Machine.runs_unaryLengthAffine (searchFactor h) 0 (List.replicate a.G.n true)
  simp only [List.length_replicate,Nat.add_zero] at hc
  have hCount := Machine.runs_compose _ _ _ _ _ hN hc
  have hHeader := Machine.runs_compose _ _ _ _ _ ha (PackingInput.prefixQuery.runs a)
  have hTolerance := Machine.runs_compose _ _ _ _ _ ha ((toleranceQuery h).runs a)
  have hJob := Machine.runs_pairOutput _ _ input _ _ hHeader (Machine.runs_pairOutput _ _ input _ _ hTolerance ht)
  have he : Machine.frameEntry.runs job (batchEntryWord job) := by
    simpa only [frameWord,batchEntryWord,List.append_nil] using Machine.runs_frameEntry job
  have hEncoded := Machine.runs_compose _ _ _ _ _ hJob he
  have hRep := Machine.runs_repeatWord (a.G.n*searchFactor h) (batchEntryWord job)
  have hBatch : (List.replicate (a.G.n*searchFactor h) (batchEntryWord job)).flatten =
      wordBatch (List.replicate (a.G.n*searchFactor h) job) := by simp only [wordBatch,List.flatMap_replicate]
  rw [hBatch] at hRep
  exact Machine.runs_pairOutput _ _ input _ _ hD (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ hCount hEncoded) hRep)

def Machine.searchPacking (h : ℚ) : Machine := (prepareSearch h).compose (Machine.foldWords (Machine.searchStep h))

theorem Machine.runs_searchPacking (a : PackingInput) {h : ℚ} (hh : 0 < h) (hh' : h ≤ 1/100)
    (w : Mix (Arcs a.G)) (hctx : a.G.context (realPoint a.g)) (hD : a.G.packing a.r a.D)
    (hw : a.G.dominated (realPoint a.g) a.r w)
    (hpot : a.G.potential h a.D ≤ (2+(nu h : ℝ))*a.G.z (realPoint a.g)) :
    ∃ Y, (Machine.searchPacking h).runs (frameWord a.word (wordBatch (w.map (moveItem a.G)))) (a.G.arcsWord Y) ∧
      a.G.packing a.r Y ∧ a.G.potential h Y ≤ a.G.potential h a.D ∧
      a.G.moveStable h (realPoint a.g) a.r w Y := by
  let t := rationalTolerance a h
  have ht : (0 : ℝ) ≤ t := by
    change 0 ≤ (rationalTolerance a h : ℝ)
    rw [rationalTolerance_cast]
    have hε : (0 : ℝ) < epsilon h := by exact_mod_cast epsilon_pos hh hh'
    have hz := hctx.2.2.2.2
    unfold Graph.tolerance
    positivity
  obtain ⟨Y,hTrace,hY,hDec,hEnd⟩ := searchTrace a h t w ht (rationalTolerance_cast a h) hctx hw hD (a.G.n*searchFactor h)
  have hStop : a.G.moveStable h (realPoint a.g) a.r w Y := by
    rcases hEnd with hEnd | hEnd
    · exact hEnd
    · have hNonneg := a.G.packing_potential_nonneg hh.le hY
      have hBudget := searchBudget_sufficient a hh hh' hctx
      exact False.elim (by linarith only [hEnd,hNonneg,hBudget,hpot])
  exact ⟨Y,Machine.runs_compose _ _ _ _ _ (runs_prepareSearch a h w) (Machine.runs_foldWords _ _ _ _ hTrace),hY,hDec,hStop⟩

end WeightedECSS
