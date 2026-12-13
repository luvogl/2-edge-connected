module

public import Solution.Frontier.FinishFrontier
public import Solution.Frontier.QuotientEncoding
public import Solution.Frontier.StopQueries
import Solution.Machines.MaskExtremes
import Solution.Machines.BitFolds
import Solution.Machines.Conditional
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.RecordProducts
import Solution.Terminal.Records
import Mathlib.Tactic

/-! Build the quotient request from the chosen physical frontier.
The two exits are recovered in their canonical order from the exit mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.ChosenFrontier
open Graph

variable (f : ChosenFrontier)

@[reducible, expose] def assembleWord : Word :=
  frameWord f.a.parsed (frameWord (familyWord f.members) (setWord f.boughtBypasses))

@[reducible, expose] def quotientInput : QuotientInput :=
  ⟨f.quotient,f.a.d,f.boughtBypasses,f.a.hD,⟨0,f.a.hN⟩⟩

private abbrev Active := {f : ChosenFrontier // f.a.X.Nonempty}

private def extreme (last : Bool) (x : Active) : E x.val.a.G :=
  if last then x.val.a.X.max' x.property else x.val.a.X.min' x.property

private def extremeQuery (last : Bool) : WordQuery (assembleWord ∘ (Subtype.val : Active → ChosenFrontier))
    (fun x => List.replicate (extreme last x).val true) :=
  let raw := WordQuery.id (assembleWord ∘ (Subtype.val : Active → ChosenFrontier))
  let X : WordQuery _ (fun x : Active => setWord x.val.a.X) := raw.left.right.right.right.right.left
  X.mapOutput (Machine.maskExtremum last) fun x => by
    obtain ⟨i,hi,hM,hRun⟩ := Machine.runs_maskExtremum last x.val.a.X x.property
    have h : i = extreme last x := by
      cases last
      · change i = x.val.a.X.min' x.property
        exact le_antisymm (hM _ (min'_mem _ x.property)) (min'_le _ _ hi)
      · change i = x.val.a.X.max' x.property
        exact le_antisymm (le_max' _ _ hi) (hM _ (max'_mem _ x.property))
    simpa only [h] using hRun

private def insideQuery (last : Bool) : WordQuery (assembleWord ∘ (Subtype.val : Active → ChosenFrontier))
    (fun x => List.replicate (insideEnd x.val.a.G x.val.a.C (extreme last x)).val true) :=
  let raw := WordQuery.id (assembleWord ∘ (Subtype.val : Active → ChosenFrontier))
  let graph : WordQuery _ (fun x : Active => graphWord x.val.a.G) := raw.left.left
  let C : WordQuery _ (fun x : Active => setWord x.val.a.C) := raw.left.right.right.right.left
  let ends := (extremeQuery last).endTicks (G := fun x : Active => x.val.a.G) (e := extreme last) graph
  let h := ends.left.maskBit (mask := fun x : Active => x.val.a.C) (i := fun x => (x.val.a.G.ends (extreme last x)).1) C
  (h.choose ends.left ends.right).castOutput fun x => by
    unfold insideEnd
    split <;> simp_all

private def exitFields : WordQuery assembleWord (fun f => frameWord [f.quotientInput.active]
    (frameWord (List.replicate f.quotientInput.leftExit.val true) (List.replicate f.quotientInput.rightExit.val true))) := by
  let raw := WordQuery.id assembleWord
  let X : WordQuery assembleWord (fun f => setWord f.a.X) := raw.left.right.right.right.right.left
  let active := X.mapOutput Machine.anyBit (fun f => by
    have h := Machine.runs_anyBit (setWord f.a.X)
    have he : (setWord f.a.X).any id = decide f.a.X.Nonempty := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_singleton,decide_eq_true_eq,id_eq]
      constructor
      · rintro ⟨b,hb,rfl⟩
        rw [setWord,List.mem_ofFn] at hb
        obtain ⟨e,he⟩ := hb
        exact ⟨e,of_decide_eq_true he⟩
      · rintro ⟨e,he⟩
        exact ⟨true,List.mem_ofFn.mpr ⟨e,decide_eq_true he⟩,rfl⟩
    rwa [he] at h)
  let yes := (WordQuery.const (assembleWord ∘ (Subtype.val : Active → ChosenFrontier)) [true]).pair
    ((insideQuery false).pair (insideQuery true))
  let no := WordQuery.const assembleWord (frameWord [false] (frameWord [] []))
  refine ⟨active.machine.chooseQuery yes.machine no.machine,fun f => ?_⟩
  apply Machine.runs_chooseQuery _ _ _ (active.runs f)
  · intro hm
    have hX : f.a.X.Nonempty := of_decide_eq_true hm
    have h := yes.runs ⟨f,hX⟩
    simpa only [quotientInput,QuotientInput.active,QuotientInput.leftExit,QuotientInput.rightExit,
      quotient,FrontierInput.canonicalQuotient,FrontierInput.canonicalExits,dite_eq_left hX,extreme,
      Bool.false_eq_true,ite_true,ite_false,Function.comp_apply] using h
  · intro hm
    have hX : ¬ f.a.X.Nonempty := of_decide_eq_false hm
    simpa only [quotientInput,QuotientInput.active,QuotientInput.leftExit,QuotientInput.rightExit,
      quotient,FrontierInput.canonicalQuotient,FrontierInput.canonicalExits,dite_eq_right hX,Fin.val_mk,List.replicate_zero]
      using no.runs f

private lemma family_nonempty_width (S : Word) (hS : S ∈ familyMasks f.members) : 1 ≤ S.length := by
  rw [familyMasks_width _ _ hS]
  exact f.a.hN

private lemma family_count_bound : f.members.card ≤ (familyMasks f.members).flatten.length := by
  have count (L : List Word) (h : ∀ s ∈ L, 1 ≤ s.length) : L.length ≤ L.flatten.length := by
    induction L with
    | nil => simp
    | cons s L ih =>
      have h' := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hs := h s List.mem_cons_self
      simp only [List.length_cons,List.flatten_cons,List.length_append]
      omega
  simpa only [familyMasks_length] using count _ f.family_nonempty_width

def routeDataQuery : WordQuery assembleWord (fun f => f.quotientInput.routeData) :=
  let raw := WordQuery.id assembleWord
  let F : WordQuery assembleWord (fun f => familyWord f.members) := raw.right.left
  let size : WordQuery assembleWord (fun f => List.replicate f.members.card true) :=
    F.mapOutput Machine.listCount (fun f => by rw [familyWord_eq]; exact Machine.runs_listCount _ _ f.family_count_bound)
  let n := raw.left.left.vertexTicks (G := fun f : ChosenFrontier => f.a.G)
  let rows : WordQuery assembleWord (fun f => f.quotientInput.rows) :=
    (n.pair F).mapOutput Machine.frameFamily (fun f => by
      change Machine.frameFamily.runs _ (wordBatch (List.ofFn fun i : Fin f.members.card => setWord (familyMember f.members i)))
      rw [familyRows_word]
      exact Machine.runs_frameMaskFamily f.a.hN f.members)
  size.pair rows

def quotientInputQuery : WordQuery assembleWord (fun f => f.quotientInput.word) :=
  let raw := WordQuery.id assembleWord
  raw.left.left.pair (raw.left.right.left.pair (raw.right.right.pair
    (raw.left.right.right.right.left.pair (routeDataQuery.pair exitFields))))

private abbrev MemberJob := (f : ChosenFrontier) × f.quotient.Id

@[reducible] private def memberJob (r : MemberJob) : Word :=
  frameWord (List.replicate r.2.val true) r.1.quotientInput.routeData

private def memberAt : WordQuery memberJob (fun r => setWord (r.1.quotient.member r.2)) :=
  let raw := WordQuery.id memberJob
  raw.left.batchLookup (i := fun r : MemberJob => r.2)
    (record := fun r i => setWord (r.1.quotient.member i)) raw.right.right

private def terminal : WordQuery memberJob (fun r => [decide (r.2 ∈ r.1.quotient.terminalMask)]) :=
  ((WordQuery.const memberJob (natWord 1)).compareNat memberAt.maskTicks.natValue).castOutput fun r => by
    congr 1
    exact decide_eq_decide.mpr (by simp [QuotientData.terminalMask])

def terminalsQuery : WordQuery assembleWord (fun f => setWord f.quotient.terminalMask) :=
  ((routeDataQuery.left.pair routeDataQuery).writeMask (dataWord := fun f : ChosenFrontier => f.quotientInput.routeData)
    (p := fun (f : ChosenFrontier) i => i ∈ f.quotient.terminalMask) terminal).castOutput
      (fun f => congrArg setWord (by ext i; simp))

def requestQuery : WordQuery assembleWord request :=
  (quotientInputQuery.pipe (QuotientInput.graphQuery.reindex quotientInput)).pair terminalsQuery

end WeightedECSS.Frontier.ChosenFrontier
