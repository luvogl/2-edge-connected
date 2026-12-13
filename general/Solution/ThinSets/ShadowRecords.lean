module

public import Solution.ThinSets.ShadowPriceEncoding
import Solution.Machines.BatchLength
import Solution.Machines.BitFolds
import Solution.Machines.MaskTests
import Solution.Machines.RationalComparison
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Mark the first copy of each nonempty shadow path with a provider. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace WeightedECSS.ThinInput

def shadowSize : WordQuery word (fun a => List.replicate (a.G.n*a.G.n) true) :=
  shadowPathTable.mapOutput Machine.batchUnaryLength (fun a => by
    simpa only [shadowPaths,List.length_ofFn] using
      Machine.runs_batchUnaryLength (List.ofFn fun i : a.G.ShadowIndex => setWord (a.G.shadowPath a.T i)))

private lemma shadow_price_pos_iff (a : ThinInput) (P : Edges a.G) :
    0 < a.G.shadowPrice a.T P ↔ (a.G.providers a.T P).Nonempty := by
  constructor
  · intro hp
    by_contra hn
    have hZero : a.G.shadowPrice a.T P = 0 := dite_eq_right hn
    exact hp.ne' hZero
  · intro hp
    obtain ⟨e,he,heq⟩ := a.G.shadowPrice_attained hp
    exact (providerAmount_pos.mpr he).trans_eq ((ite_eq_left he).trans heq)

private def shadowArgs (a : ThinInput) : Word :=
  frameWord (List.replicate (a.G.n*a.G.n) true) (frameWord a.shadowPaths a.providerData)

private def shadowArgsQuery : WordQuery word shadowArgs := shadowSize.pair (shadowPathTable.pair inputProviderData)

abbrev ShadowRequest := (a : ThinInput) × a.G.ShadowIndex

private def shadowInput (x : ShadowRequest) : Word :=
  frameWord (List.replicate x.2.val true) (shadowArgs x.1)

private def readShadowPath : WordQuery shadowInput (fun x => setWord (x.1.G.shadowPath x.1.T x.2)) :=
  let fields := WordQuery.id shadowInput
  WordQuery.batchLookup (n := fun x : ShadowRequest => x.1.G.n*x.1.G.n) (i := Sigma.snd)
    (record := fun a j => setWord (a.1.G.shadowPath a.1.T j)) fields.left fields.right.right.left

private def shadowEarlierData (x : ShadowRequest) : Word :=
  frameWord (List.replicate x.2.val true)
    (frameWord (setWord (x.1.G.shadowPath x.1.T x.2)) x.1.shadowPaths)

private def shadowEarlierEntry :
    WordQuery (fun x : (y : ShadowRequest) × y.1.G.ShadowIndex =>
      frameWord (List.replicate x.2.val true) (shadowEarlierData x.1))
    (fun x => [decide (x.2 < x.1.2 → x.1.1.G.shadowPath x.1.1.T x.2 ≠ x.1.1.G.shadowPath x.1.1.T x.1.2)]) :=
  let parts := WordQuery.id (fun x : (y : ShadowRequest) × y.1.G.ShadowIndex =>
    frameWord (List.replicate x.2.val true) (shadowEarlierData x.1))
  let lt := parts.left.natValue.compareNat parts.right.left.natValue
  let other := WordQuery.batchLookup (n := fun x : (y : ShadowRequest) × y.1.G.ShadowIndex => x.1.1.G.n*x.1.1.G.n)
    (i := Sigma.snd) (record := fun a j => setWord (a.1.1.G.shadowPath a.1.1.T j)) parts.left parts.right.right.right
  let same : WordQuery _ (fun x : (y : ShadowRequest) × y.1.G.ShadowIndex =>
      [decide (x.1.1.G.shadowPath x.1.1.T x.2 = x.1.1.G.shadowPath x.1.1.T x.1.2)]) :=
    (other.pair parts.right.right.left).mapOutput Machine.equalMasks (fun x =>
      Machine.runs_equalMasks (x.1.1.G.shadowPath x.1.1.T x.2) (x.1.1.G.shadowPath x.1.1.T x.1.2))
  (lt.notBit.orBit same.notBit).castOutput (fun x => by
    apply congrArg (fun z : Bool => [z])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,not_decide_eq_true,decide_eq_true_eq]
    constructor
    · rintro (h | h) hj
      · exact (h hj).elim
      · exact h
    · intro h
      by_cases hj : x.2 < x.1.2
      · exact Or.inr (h hj)
      · exact Or.inl hj)

private def firstCopy : WordQuery shadowInput
    (fun x => [decide (∀ j : x.1.G.ShadowIndex, j < x.2 → x.1.G.shadowPath x.1.T j ≠ x.1.G.shadowPath x.1.T x.2)]) :=
  let parts := WordQuery.id shadowInput
  let query : WordQuery shadowInput shadowEarlierData := parts.left.pair (readShadowPath.pair parts.right.right.left)
  WordQuery.checkAll (n := fun x : ShadowRequest => x.1.G.n*x.1.G.n) (dataWord := shadowEarlierData)
    (p := fun x j => j < x.2 → x.1.G.shadowPath x.1.T j ≠ x.1.G.shadowPath x.1.T x.2)
    (parts.right.left.pair query) shadowEarlierEntry

private def readShadowPrice : WordQuery shadowInput (fun x => ratWord (x.1.G.shadowPrice x.1.T (x.1.G.shadowPath x.1.T x.2))) :=
  let dataWord := (WordQuery.id shadowInput).right.right.right
  (readShadowPath.pair dataWord).pipe (priceByMask.reindex (fun x : ShadowRequest => ⟨x.1,x.1.G.shadowPath x.1.T x.2⟩))

private def shadowNonempty : WordQuery shadowInput (fun x => [decide (x.1.G.shadowPath x.1.T x.2).Nonempty]) :=
  readShadowPath.mapOutput Machine.anyBit fun x => by
    have h := Machine.runs_anyBit (setWord (x.1.G.shadowPath x.1.T x.2))
    have he : (setWord (x.1.G.shadowPath x.1.T x.2)).any id = decide (x.1.G.shadowPath x.1.T x.2).Nonempty := by
      apply Bool.eq_iff_iff.mpr
      simp [setWord,Finset.Nonempty,decide_eq_true_eq]
      by_cases hp : ∃ i, i ∈ x.1.G.shadowPath x.1.T x.2 <;> simp [hp]
    rwa [he] at h

private def shadowActiveQuery : WordQuery shadowInput (fun x => [decide (x.1.G.shadowActive x.1.T x.2)]) :=
  let pos := ((WordQuery.const shadowInput (ratWord 0)).append readShadowPrice).mapOutput Machine.lessRat (fun x =>
    Machine.runs_lessRat 0 (x.1.G.shadowPrice x.1.T (x.1.G.shadowPath x.1.T x.2)))
  ((shadowNonempty.andBit pos).andBit firstCopy).castOutput fun x => by
    apply congrArg (fun z : Bool => [z])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Graph.shadowActive,Graph.shadow,shadow_price_pos_iff]
    have hPath : ∃ u v, x.1.G.shadowPath x.1.T x.2 = x.1.G.path x.1.T u v :=
      ⟨(finProdFinEquiv.symm x.2).1,(finProdFinEquiv.symm x.2).2,rfl⟩
    simp only [hPath,true_and,decide_eq_true_eq]

@[expose] def shadowRecord (a : ThinInput) (i : a.G.ShadowIndex) : Word :=
  frameWord (setWord (a.G.shadowPath a.T i))
    (frameWord [decide (a.G.shadowActive a.T i)] (ratWord (a.G.shadowPrice a.T (a.G.shadowPath a.T i))))

private def shadowRecordQuery : WordQuery shadowInput (fun x => x.1.shadowRecord x.2) :=
  readShadowPath.pair (shadowActiveQuery.pair readShadowPrice)

def shadowTable : WordQuery word (fun a => wordBatch (List.ofFn a.shadowRecord)) :=
  WordQuery.indexedFramed (n := fun a : ThinInput => a.G.n*a.G.n) (dataWord := shadowArgs)
    (entry := shadowRecord) (shadowSize.pair shadowArgsQuery) shadowRecordQuery

end WeightedECSS.ThinInput
