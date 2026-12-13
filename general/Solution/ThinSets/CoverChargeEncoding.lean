module

public import Solution.ThinSets.CoverShadowFacts
public import Solution.Optimization.RationalArithmetic
import Solution.Machines.MaskMinimum
import Solution.Machines.UnaryArithmetic
import Mathlib.Algebra.BigOperators.Fin

/-! Assign the local charges used in the marginal objective. -/

public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS

namespace WordQuery
variable {A : Type} {input : A → Word}

def mulUnary {m n : A → ℕ} (p : WordQuery input (fun x => List.replicate (m x) true))
    (q : WordQuery input (fun x => List.replicate (n x) true)) :
    WordQuery input (fun x => List.replicate (m x * n x) true) :=
  (p.pair q).mapOutput Machine.repeatWord fun x => Machine.runs_multiplyUnary (m x) (n x)

def succUnary {m : A → ℕ} (p : WordQuery input (fun x => List.replicate (m x) true)) :
    WordQuery input (fun x => List.replicate (m x+1) true) :=
  ((WordQuery.const input [true]).append p).castOutput fun _ => List.replicate_succ.symm

end WordQuery

namespace ThinInput

private abbrev HomeBackup := (v : CoverVertex) × Fin v.1.U.card

private def homeBackupData (x : HomeBackup) : Word :=
  frameWord (List.replicate x.2.val true) (coverVertexWord x.1)

private abbrev HomeBackupEdge := (p : HomeBackup) × E p.1.1.G

private def homeBackupEdgeData (x : HomeBackupEdge) : Word :=
  frameWord (List.replicate x.2.val true) (homeBackupData x.1)

private def hasHomeBackupEdge : WordQuery homeBackupEdgeData (fun x =>
    [decide (firstSelected (x.1.1.1.referenceAt x.1.2).val x.2 ∧
      (x.1.1.1.G.rootEnds x.1.1.1.T x.1.1.1.r x.2).2 = x.1.1.2)]) :=
  let parts := WordQuery.id homeBackupEdgeData
  let table := parts.right.right.right
  let mask := (tableBackup (A := HomeBackupEdge) (a := fun x => x.1.1.1)
    (j := fun x => x.1.2) table parts.right.left).left
  let edge := tableRootedEdge (A := HomeBackupEdge) (a := fun x => x.1.1.1) (e := Sigma.snd) table parts.left
  let first := (parts.left.pair mask).mapOutput Machine.firstSelectedBit (fun x =>
    Machine.runs_firstSelectedBit (x.1.1.1.referenceAt x.1.2).val x.2)
  let owned := edge.right.natValue.eqNat parts.right.right.left.natValue
  (first.andBit owned).castOutput fun _ => by simp only [Fin.val_inj,Bool.decide_and]

private lemma homeBackup_iff (a : ThinInput) (v : V a.G) (P : a.U) :
    (∃ e, firstSelected P.val e ∧ (a.G.rootEnds a.T a.r e).2 = v) ↔
      (a.G.rootEnds a.T a.r (a.G.backupFirst a.reference P)).2 = v := by
  let f := a.G.backupFirst a.reference P
  have hf : firstSelected P.val f := ⟨a.G.backupFirst_mem a.reference P,
    fun ⟨e,he,hlt⟩ => (not_lt_of_ge (min'_le _ _ he)) hlt⟩
  refine ⟨?_,fun h => ⟨f,hf,h⟩⟩
  rintro ⟨e,he,h⟩
  have heq : e = f := le_antisymm
    (le_of_not_gt fun hn => he.2 ⟨f,hf.1,hn⟩) (min'_le _ _ he.1)
  change (a.G.rootEnds a.T a.r f).2 = v
  exact heq ▸ h

private def homeBackupTerm : WordQuery homeBackupData (fun x => ratWord
    (if (x.1.1.G.rootEnds x.1.1.T x.1.1.r (x.1.1.G.backupFirst x.1.1.reference (x.1.1.referenceAt x.2))).2 = x.1.2
      then x.1.1.G.shadowPrice x.1.1.T (x.1.1.referenceAt x.2).val else 0)) :=
  let parts := WordQuery.id homeBackupData
  let a := fun x : HomeBackup => x.1.1
  let table := parts.right.right
  let count := tableEdgeSize (a := a) table
  let hasHome := WordQuery.checkExists (n := fun x : HomeBackup => x.1.1.G.m) (dataWord := homeBackupData)
    (p := fun x e => firstSelected (x.1.1.referenceAt x.2).val e ∧ (x.1.1.G.rootEnds x.1.1.T x.1.1.r e).2 = x.1.2)
    (count.pair parts) hasHomeBackupEdge
  let price := (tableBackup (A := HomeBackup) (a := a) (j := Sigma.snd) table parts.left).right
  (hasHome.choose price (WordQuery.const homeBackupData (ratWord 0))).castOutput fun x => by
    simp only [decide_eq_true_eq,homeBackup_iff]
    split <;> rfl

def backupPriceAtVertex : WordQuery coverVertexWord (fun x => ratWord (x.1.homeBackupPrice x.2)) :=
  let parts := WordQuery.id coverVertexWord
  let counts := tableBackupSize (a := Sigma.fst) parts.right
  let source := WordQuery.indexedFramed (n := fun v : CoverVertex => v.1.U.card) (dataWord := coverVertexWord)
    (entry := fun x j => ratWord (if (x.1.G.rootEnds x.1.T x.1.r
      (x.1.G.backupFirst x.1.reference (x.1.referenceAt j))).2 = x.2
      then x.1.G.shadowPrice x.1.T (x.1.referenceAt j).val else 0)) (counts.pair parts) homeBackupTerm
  source.mapOutput Machine.sumRat fun x => by
    let f (P : x.1.U) := if (x.1.G.rootEnds x.1.T x.1.r (x.1.G.backupFirst x.1.reference P)).2 = x.2 then
      x.1.G.shadowPrice x.1.T P.val else 0
    have h := Machine.runs_sumRat (List.ofFn (f ∘ x.1.referenceAt))
    have he : (List.ofFn (f ∘ x.1.referenceAt)).sum = x.1.homeBackupPrice x.2 := by
      rw [List.sum_ofFn]
      exact Fintype.sum_equiv x.1.referenceOrder _ f fun _ => rfl
    rw [he] at h
    simpa only [List.map_ofFn,Function.comp_def,f] using h

private abbrev HomeShadow := (v : CoverVertex) × v.1.G.ShadowIndex

private def homeShadowInput (x : HomeShadow) : Word :=
  frameWord (List.replicate x.2.val true) (coverVertexWord x.1)

private lemma shadowOwner_iff (a : ThinInput) (v : V a.G) (i : a.G.ShadowIndex) :
    a.G.shadowOwner i = v ↔ ¬ i.val < v.val*a.G.n ∧ i.val < (v.val+1)*a.G.n := by
  have hn : 0 < a.G.n := Nat.zero_lt_of_lt v.isLt
  change (Fin.divNat i) = v ↔ _
  rw [← Fin.val_inj]
  change i.val / a.G.n = v.val ↔ _
  rw [Nat.eq_iff_le_and_ge,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hn,Nat.le_div_iff_mul_le hn]
  simp only [not_lt, and_comm]

private def homeShadowTerm : WordQuery homeShadowInput (fun x => ratWord (x.1.1.homeShadowPrice x.1.2 x.2)) :=
  let parts := WordQuery.id homeShadowInput
  let table := parts.right.right
  let count := tableVertexSize (A := HomeShadow) (a := fun x => x.1.1) table
  let v := parts.right.left
  let lower := (v.mulUnary count).natValue
  let upper := (v.succUnary.mulUnary count).natValue
  let index := parts.left.natValue
  let own := (index.compareNat lower).notBit.andBit (index.compareNat upper)
  let price := (tableShadow (A := HomeShadow) (a := fun x => x.1.1) (i := Sigma.snd) table parts.left).right.right
  (own.choose price (WordQuery.const homeShadowInput (ratWord 0))).castOutput fun x => by
    simp only [Bool.and_eq_true,not_decide_eq_true,decide_eq_true_eq,homeShadowPrice,shadowOwner_iff]
    split <;> rfl

def shadowPricesAtVertex : WordQuery coverVertexWord (fun x => vectorWord (x.1.homeShadowPrice x.2)) :=
  let parts := WordQuery.id coverVertexWord
  let count := tableShadowSize (a := Sigma.fst) parts.right
  (WordQuery.indexed (n := fun x : CoverVertex => x.1.G.n*x.1.G.n) (dataWord := coverVertexWord)
    (entry := fun x i => ratWord (x.1.homeShadowPrice x.2 i)) (count.pair parts) homeShadowTerm).castOutput fun _ =>
    by simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

end ThinInput
end WeightedECSS
