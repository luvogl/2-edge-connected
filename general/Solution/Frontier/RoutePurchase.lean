module

public import Solution.Frontier.RouteNetwork
public import Solution.Machines.QueryFields
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Read back a cheapest route using two exact rooted purchase calls. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier

namespace RouteNetwork

@[expose] def word (a : RouteNetwork) : Word :=
  frameWord (List.replicate a.m true) (a.rooted a.spend a.enabled).word

end RouteNetwork

private structure FirstAnswer where
  a : RouteNetwork
  p : Fin (a.m+a.n) → ℚ

private def FirstAnswer.bits (d : FirstAnswer) : Finset (Fin (d.a.m+d.a.n)) :=
  univ.filter fun i => 0 < d.p i

private def FirstAnswer.word (d : FirstAnswer) : Word := frameWord d.a.word (setWord d.bits)

@[reducible] private def FirstAnswer.restricted (d : FirstAnswer) : RootedPurchaseNetwork :=
  d.a.rooted (fun _ => 1) (fun i => decide (i ∈ d.a.support d.p))

private abbrev ReducedSlot := (d : FirstAnswer) × Fin (d.a.m+d.a.n)
private def reducedSlot (s : ReducedSlot) : Word := frameWord (List.replicate s.2.val true) s.1.word

private def reducedFlags : WordQuery reducedSlot (fun s =>
    frameWord [s.1.restricted.enabled s.2] (ratWord (s.1.restricted.price s.2))) :=
  let raw := WordQuery.id reducedSlot
  let width := raw.right.left.left.natValue
  let marked := raw.left.maskBit (mask := fun s : ReducedSlot => s.1.bits) (i := fun s => s.2) raw.right.right
  let main := marked.pair (WordQuery.const reducedSlot (ratWord 1))
  let free := WordQuery.const reducedSlot (frameWord [true] (ratWord 0))
  ((raw.left.natValue.compareNat width).choose main free).castOutput fun s => by
    obtain ⟨d,i⟩ := s
    refine Fin.addCases ?_ ?_ i
    · intro j
      have hj : (j.castAdd d.a.n).val < d.a.m := j.isLt
      simp only [hj,decide_true,ite_true,FirstAnswer.restricted,RouteNetwork.rooted,Fin.addCases_left]
      congr 2
      exact decide_eq_decide.mpr (by simp [FirstAnswer.bits,RouteNetwork.support])
    · intro j
      have hj : ¬ (j.natAdd d.a.m).val < d.a.m := by change ¬ (d.a.m+j.val < d.a.m); omega
      simp only [hj,decide_false,Bool.false_eq_true,ite_false,FirstAnswer.restricted,RouteNetwork.rooted,Fin.addCases_right]

private def reducedRow : WordQuery reducedSlot (fun s => s.1.restricted.row s.2) :=
  let raw := WordQuery.id reducedSlot
  let rows : WordQuery reducedSlot (fun s => wordBatch (List.ofFn (s.1.a.rooted s.1.a.spend s.1.a.enabled).row)) :=
    raw.right.left.right.right.right
  let existing := raw.left.batchLookup (i := fun s : ReducedSlot => s.2) rows
  existing.left.pair (existing.right.left.pair reducedFlags)

private def reducedRequest : WordQuery FirstAnswer.word (fun d => d.restricted.word) :=
  let raw := WordQuery.id FirstAnswer.word
  let original := raw.left.right
  let args := original.left.right.pair raw
  let rows := args.indexedFramed (dataWord := FirstAnswer.word) (entry := fun d i => d.restricted.row i) reducedRow
  original.left.pair (original.right.left.pair rows)

def MachineRoute : Machine :=
  let head := (WordQuery.id RouteNetwork.word).left.machine
  let network := (WordQuery.id RouteNetwork.word).right.machine
  let first := Machine.identityWord.pairOutput (network.compose Machine.minimumRootedPurchase)
  let second := (first.compose reducedRequest.machine).compose Machine.minimumRootedPurchase
  (head.pairOutput second).compose Machine.takeCountedPrefix

private lemma mask_support (a : RouteNetwork) (p : Fin (a.m+a.n) → ℚ) :
    (List.ofFn fun i => decide (0 < p i)) = setWord (a.support p) ++
      (List.ofFn fun j : Fin a.n => decide (0 < p (j.natAdd a.m))) := by
  simp only [setWord,← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    congr 1
    apply propext
    constructor
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    · intro h
      exact (mem_filter.mp h).2
  · intro j
    rw [Fin.append_right]

/-- Given any enabled route, the machine returns the labels of a cheapest
one. The order of the labels is recovered by the route specification. -/
theorem cheapest_route (a : RouteNetwork)
    (hExists : ∃ A l, a.Walk A a.source a.target l ∧ ∀ i ∈ A, a.enabled i = true) :
    ∃ A, MachineRoute.runs a.word (setWord A) ∧ (∃ l, a.Walk A a.source a.target l ∧ l.toFinset = A) ∧
      (∀ i ∈ A, a.enabled i = true) ∧
      ∀ B l, a.Walk B a.source a.target l → (∀ i ∈ B, a.enabled i = true) →
        (∑ i ∈ A,a.spend i) ≤ ∑ i ∈ B,a.spend i := by
  obtain ⟨S,route,hRoute,hEnabled⟩ := hExists
  obtain ⟨p,hp,hBinary,hMin,hRun⟩ := Machine.runs_minimumRootedPurchase (a.rooted a.spend a.enabled)
    ⟨a.lift S,a.lift_feasible hRoute a.spend hEnabled⟩
  let d : FirstAnswer := ⟨a,p⟩
  obtain ⟨l,hl⟩ := a.support_has_walk hp
  have hOn (i : Fin a.m) (hi : i ∈ a.support p) : decide (i ∈ a.support p) = true := decide_eq_true hi
  obtain ⟨q,hq,hqBin,hqMin,hqRun⟩ := Machine.runs_minimumRootedPurchase d.restricted
    ⟨a.lift (a.support p),a.lift_feasible hl (fun _ => 1) hOn⟩
  let B := a.support q
  have hSub : B ⊆ a.support p := fun i hi => of_decide_eq_true (a.support_enabled hq hi)
  obtain ⟨r,hr⟩ := a.support_has_walk hq
  have hrw := RouteNetwork.Walk.restrict_labels a hr
  have hrSub := RouteNetwork.Walk.labels_subset a hr
  have hR : ∀ i ∈ r.toFinset, decide (i ∈ a.support p) = true := fun i hi => hOn i (hSub (hrSub hi))
  have hLeast := a.optimum_route hq hqBin hqMin hrw hR
  have hCard : B.card ≤ r.toFinset.card := by
    change (∑ i ∈ B,(1 : ℚ)) ≤ ∑ i ∈ r.toFinset,(1 : ℚ) at hLeast
    simp only [sum_const,nsmul_eq_mul,mul_one] at hLeast
    exact_mod_cast hLeast
  have hMask := eq_of_subset_of_card_le hrSub hCard
  have hFirst := Machine.runs_compose _ _ _ _ _ ((WordQuery.id RouteNetwork.word).right.runs a) hRun
  have hFirst' : (Machine.minimumRootedPurchase).runs (a.rooted a.spend a.enabled).word (setWord d.bits) := by
    simpa only [FirstAnswer.bits,setWord,mem_filter,mem_univ,true_and] using hRun
  have hPair : (Machine.identityWord.pairOutput
      ((WordQuery.id RouteNetwork.word).right.machine.compose Machine.minimumRootedPurchase)).runs a.word d.word :=
    Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_identityWord a.word)
      (Machine.runs_compose _ _ _ _ _ ((WordQuery.id RouteNetwork.word).right.runs a) hFirst')
  have hSecond := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hPair (reducedRequest.runs d)) hqRun
  rw [mask_support a q] at hSecond
  have hTrunc : Machine.takeCountedPrefix.runs
      (frameWord (List.replicate a.m true) (setWord B ++ List.ofFn (fun j : Fin a.n => decide (0 < q (j.natAdd a.m)))))
      (setWord B) := by simpa only [setWord,List.length_ofFn] using
        Machine.runs_takeCountedPrefix (setWord B) (List.ofFn (fun j : Fin a.n => decide (0 < q (j.natAdd a.m))))
  refine ⟨B,Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    ((WordQuery.id RouteNetwork.word).left.runs a) hSecond) hTrunc,⟨r,hr,hMask⟩,
    fun i hi => a.support_enabled hp (hSub hi),?_⟩
  intro A l hA hOK
  exact (sum_le_sum_of_subset_of_nonneg hSub fun i _ _ => a.nonneg i).trans (a.optimum_route hp hBinary hMin hA hOK)

end WeightedECSS.Frontier
