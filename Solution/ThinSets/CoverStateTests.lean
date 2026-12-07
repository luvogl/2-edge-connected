module

public import Solution.ThinSets.CoverChargeEncoding
public import Solution.Optimization.MaskedSum
import Solution.Machines.BitQueries
import Solution.Machines.MaskOperations
import Solution.Machines.MaskTests

/-! Evaluate a bag's legality, two bags' compatibility, and their objective coefficients. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

abbrev VertexBag (b : ℕ) := (v : CoverVertex) × v.1.G.CoverState b

@[expose] def allowedData {b : ℕ} (x : VertexBag b) : Word :=
  frameWord (bagWord x.2) (frameWord (setWord (x.1.1.allowedShadows x.1.2)) (setWord (x.1.1.incomingShadows x.1.2)))

def allowedState {b : ℕ} : WordQuery (allowedData (b := b))
    (fun x => [decide (x.1.1.G.stateAllowed x.1.1.T x.1.1.r x.1.1.U x.1.2 x.2)]) :=
  let fields := WordQuery.id (allowedData (b := b))
  let bag := fields.left.left
  let flag := fields.left.right
  let allowed := fields.right.left
  let incoming := fields.right.right
  let subset := (bag.pair allowed).mapOutput Machine.subsetMask (fun x =>
    Machine.runs_subsetMask x.2.indices (x.1.1.allowedShadows x.1.2))
  let disjoint := (bag.pair incoming).mapOutput Machine.disjointMasks (fun x =>
    Machine.runs_disjointMasks x.2.indices (x.1.1.incomingShadows x.1.2))
  (subset.andBit (flag.notBit.orBit disjoint.notBit)).castOutput fun x => by
    apply congrArg (fun z : Bool => [z])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
      x.1.1.allowed_iff]
    constructor
    · rintro ⟨h,(hn | hd)⟩
      · exact ⟨h,fun ht => by simp [ht] at hn⟩
      · exact ⟨h,fun _ => hd⟩
    · rintro ⟨h,hf⟩
      cases hs : x.2.2
      · exact ⟨h,Or.inl rfl⟩
      · exact ⟨h,Or.inr (hf hs)⟩

abbrev EdgeBags (b : ℕ) := (e : CoverEdge) × e.1.G.CoverState b × e.1.G.CoverState b

@[expose] def compatibleData {b : ℕ} (x : EdgeBags b) : Word :=
  frameWord (bagWord x.2.1) (frameWord (bagWord x.2.2)
    (frameWord (setWord (x.1.1.crossingShadows x.1.2)) [decide (x.1.1.repeatedBackup x.1.2)]))

private def restrictBag {A : Type} {input : A → Word} {n : A → ℕ}
    {a b : (x : A) → Finset (Fin (n x))}
    (bag : WordQuery input (fun x => setWord (a x))) (crossing : WordQuery input (fun x => setWord (b x))) :
    WordQuery input (fun x => setWord (a x ∩ b x)) :=
  (bag.pair crossing).mapOutput (Machine.zipMasks (· && ·)) fun x => by
    have h := Machine.runs_zipMasks (· && ·) (setWord (a x)) (setWord (b x)) (by simp [setWord])
    rw [zipMasks_setWord _ _ _ (a x ∩ b x) (fun i => by simp [Bool.decide_and])] at h
    exact h

def compatibleStates {b : ℕ} : WordQuery (compatibleData (b := b))
    (fun x => [decide (x.1.1.G.stateCompatible x.1.1.T x.1.1.r x.1.1.U x.1.2 x.2.1 x.2.2)]) :=
  let fields := WordQuery.id (compatibleData (b := b))
  let crossing := fields.right.right.left
  let left := restrictBag fields.left.left crossing
  let right := restrictBag fields.right.left.left crossing
  let same := (left.pair right).mapOutput Machine.equalMasks (fun x =>
    Machine.runs_equalMasks (x.2.1.indices ∩ x.1.1.crossingShadows x.1.2) (x.2.2.indices ∩ x.1.1.crossingShadows x.1.2))
  let join := fields.right.right.right
  let leftFlag := fields.left.right
  let rightFlag := fields.right.left.right
  let sameFlag : WordQuery (compatibleData (b := b)) (fun x => [decide (x.2.1.2 = x.2.2.2)]) :=
    ⟨leftFlag.machine.combineBits (fun p q => p == q) rightFlag.machine, fun x => by
      have h := Machine.runs_combineBits (fun p q : Bool => p == q) _ _ (leftFlag.runs x) (rightFlag.runs x)
      have he : (x.2.1.2 == x.2.2.2) = decide (x.2.1.2 = x.2.2.2) := by
        cases x.2.1.2 <;> cases x.2.2.2 <;> decide
      rwa [he] at h⟩
  (same.andBit (join.notBit.orBit sameFlag)).castOutput fun x => by
    apply congrArg (fun z : Bool => [z])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,not_decide_eq_true,decide_eq_true_eq,x.1.1.compatible_iff]
    constructor
    · rintro ⟨h,hn | hf⟩
      · exact ⟨h,fun hh => (hn hh).elim⟩
      · exact ⟨h,fun _ => hf⟩
    · rintro ⟨h,hf⟩
      by_cases hp : x.1.1.repeatedBackup x.1.2
      · exact ⟨h,Or.inr (hf hp)⟩
      · exact ⟨h,Or.inl hp⟩

abbrev PricedVertexBag (b : ℕ) := VertexBag b × ℚ

@[expose] def bagCostInput {b : ℕ} (x : PricedVertexBag b) : Word :=
  frameWord (ratWord x.2) (frameWord (bagWord x.1.2)
    (frameWord (ratWord (x.1.1.1.homeBackupPrice x.1.1.2)) (vectorWord (x.1.1.1.homeShadowPrice x.1.1.2))))

def writeBagCost {b : ℕ} : WordQuery (bagCostInput (b := b))
    (fun x => ratWord (x.1.1.1.G.coverCost x.1.1.1.reference x.2 (.inl (x.1.1.2,x.1.2)))) :=
  let fields := WordQuery.id (bagCostInput (b := b))
  let q := fields.left
  let bag := fields.right.left
  let backup := fields.right.right.left
  let shadows := fields.right.right.right
  let backupPrice : WordQuery (bagCostInput (b := b))
      (fun x => ratWord (x.1.1.1.G.backupCharge x.1.1.1.reference x.1.1.2 x.1.2)) :=
    (bag.right.choose backup (WordQuery.const (bagCostInput (b := b)) (ratWord 0))).castOutput fun x => by
      rw [x.1.1.1.backupCharge_eq]
      split <;> rfl
  let shadowPrice := (bag.left.pair shadows).mapOutput Machine.maskedSum fun x => by
    rw [x.1.1.1.shadowCharge_eq]
    exact Machine.runs_maskedSum x.1.2.indices (x.1.1.1.homeShadowPrice x.1.1.2)
  let scaledBackup := (q.pair backupPrice).mapOutput Machine.multiplyRat fun x =>
    Machine.runs_multiplyRat x.2 (x.1.1.1.G.backupCharge x.1.1.1.reference x.1.1.2 x.1.2)
  (scaledBackup.pair shadowPrice).mapOutput Machine.subtractRat fun x =>
    Machine.runs_subtractRat (x.2 * x.1.1.1.G.backupCharge x.1.1.1.reference x.1.1.2 x.1.2)
      (x.1.1.1.G.shadowCharge x.1.1.1.T x.1.1.2 x.1.2)

end BoundedWeights.ThinInput
