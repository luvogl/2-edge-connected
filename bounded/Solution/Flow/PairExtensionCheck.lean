module

public import Solution.Flow.DirectedReachEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.FrameOperations
import Solution.Machines.IndexedQueries
import Solution.Machines.MaskOperations

/-! Check the extension condition for a partial pair of rooted trees. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

@[expose] def Graph.directedHeader (G : Graph) : Word :=
  frameWord (List.replicate G.n true) (frameWord (List.replicate (G.m+G.m) true) G.directedTable)

private def fullReachInput (G : Graph) (D : Arcs G) (A : Shore G) : Word :=
  frameWord G.directedHeader (frameWord (G.arcsWord D) (setWord A))

private noncomputable def allDirectedReach : Machine :=
  let header := Machine.keepFrameContext
  let n := header.compose Machine.keepFrameContext
  let after := header.compose Machine.takeFramePayload
  let m := after.compose Machine.keepFrameContext
  let table := after.compose Machine.takeFramePayload
  let args := Machine.takeFramePayload
  let D := args.compose Machine.keepFrameContext
  let A := args.compose Machine.takeFramePayload
  (n.pairOutput (A.pairOutput (m.pairOutput (D.pairOutput table)))).compose
    (Machine.markedDirectedReach.compose Machine.allBits)

private lemma runs_allDirectedReach (G : Graph) (D : Arcs G) (A : Shore G) :
    allDirectedReach.runs (fullReachInput G D A) [decide (G.directedReach D A = univ)] := by
  let h := G.directedHeader
  let dataWord := frameWord (G.arcsWord D) (setWord A)
  let w := fullReachInput G D A
  let n := List.replicate G.n true
  let m := List.replicate (G.m+G.m) true
  let rest := frameWord m G.directedTable
  have hh := Machine.runs_keepFrameContext h dataWord
  have hn := Machine.runs_compose _ _ _ _ _ hh (Machine.runs_keepFrameContext n rest)
  have hr := Machine.runs_compose _ _ _ _ _ hh (Machine.runs_takeFramePayload n rest)
  have hm := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext m G.directedTable)
  have ht := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload m G.directedTable)
  have ha := Machine.runs_takeFramePayload h dataWord
  have hD := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (G.arcsWord D) (setWord A))
  have hA := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (G.arcsWord D) (setWord A))
  have hp := Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_pairOutput _ _ w _ _ hA
    (Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_pairOutput _ _ w _ _ hD ht)))
  let R := G.directedReach D A
  have hAll := Machine.runs_allBits (setWord R)
  have he : (setWord R).all id = decide (R = univ) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,id_eq,setWord,List.mem_ofFn,decide_eq_true_eq]
    constructor
    · intro q
      exact eq_univ_of_forall fun i => of_decide_eq_true (q _ ⟨i,rfl⟩)
    · rintro he b ⟨i,rfl⟩
      rw [he]
      exact decide_eq_true (mem_univ _)
  rw [he] at hAll
  exact Machine.runs_compose _ _ _ _ _ hp (Machine.runs_compose _ _ _ _ _ (Machine.runs_markedDirectedReach G D A) hAll)

@[expose] def Graph.pairExtensionWord (G : Graph) (D : Arcs G) (R S : Shore G) : Word :=
  frameWord G.directedHeader (frameWord (G.arcsWord D) (frameWord (setWord R) (setWord S)))

private noncomputable def eraseThenReach : Machine :=
  let i := Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let header := args.compose Machine.keepFrameContext
  let dataWord := args.compose Machine.takeFramePayload
  let D := dataWord.compose Machine.keepFrameContext
  let seed := dataWord.compose Machine.takeFramePayload
  let erased := (i.pairOutput D).compose Machine.eraseMaskBit
  (header.pairOutput (erased.pairOutput seed)).compose allDirectedReach

private lemma runs_eraseThenReach (G : Graph) (D : Arcs G) (A : Shore G) (i : Fin (G.m+G.m)) :
    eraseThenReach.runs (frameWord (List.replicate i.val true) (fullReachInput G D A))
      [decide (G.directedReach (D.erase (G.bidirectedArc i)) A = univ)] := by
  let I := List.replicate i.val true
  let dataWord := frameWord (G.arcsWord D) (setWord A)
  let args := fullReachInput G D A
  let w := frameWord I args
  have hi := Machine.runs_keepFrameContext I args
  have ha := Machine.runs_takeFramePayload I args
  have hh := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext G.directedHeader dataWord)
  have hd := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload G.directedHeader dataWord)
  have hD := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_keepFrameContext (G.arcsWord D) (setWord A))
  have hA := Machine.runs_compose _ _ _ _ _ hd (Machine.runs_takeFramePayload (G.arcsWord D) (setWord A))
  have hErase := Machine.runs_eraseMaskBit (G.arcMask D) i
  rw [← G.arcMask_erase D i,← G.arcsWord_arcMask D,← G.arcsWord_arcMask (D.erase (G.bidirectedArc i))] at hErase
  have hD' := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hD) hErase
  have hp := Machine.runs_pairOutput _ _ w _ _ hh (Machine.runs_pairOutput _ _ w _ _ hD' hA)
  exact Machine.runs_compose _ _ _ _ _ hp (runs_allDirectedReach G (D.erase (G.bidirectedArc i)) A)

noncomputable def Machine.checkPairExtension : Machine :=
  let header := Machine.keepFrameContext
  let m := (header.compose Machine.takeFramePayload).compose Machine.keepFrameContext
  let args := Machine.takeFramePayload
  let D := args.compose Machine.keepFrameContext
  let shores := args.compose Machine.takeFramePayload
  let R := shores.compose Machine.keepFrameContext
  let S := shores.compose Machine.takeFramePayload
  let left := (header.pairOutput (D.pairOutput R)).compose allDirectedReach
  let right := (header.pairOutput (D.pairOutput S)).compose allDirectedReach
  let both := (R.pairOutput S).compose (Machine.zipMasks (· || ·))
  let tests := (m.pairOutput (header.pairOutput (D.pairOutput both))).compose (Machine.indexedAll eraseThenReach)
  left.andQuery (right.andQuery tests)

theorem Machine.runs_checkPairExtension (G : Graph) (D : Arcs G) (R S : Shore G) :
    Machine.checkPairExtension.runs (G.pairExtensionWord D R S) [decide (CanExtendRootedPair G D R S)] := by
  let h := G.directedHeader
  let rs := frameWord (setWord R) (setWord S)
  let args := frameWord (G.arcsWord D) rs
  let w := G.pairExtensionWord D R S
  let n := List.replicate G.n true
  let m := List.replicate (G.m+G.m) true
  have hh := Machine.runs_keepFrameContext h args
  have ha := Machine.runs_takeFramePayload h args
  have hTail := Machine.runs_compose _ _ _ _ _ hh (Machine.runs_takeFramePayload n (frameWord m G.directedTable))
  have hm := Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_keepFrameContext m G.directedTable)
  have hD := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_keepFrameContext (G.arcsWord D) rs)
  have hr := Machine.runs_compose _ _ _ _ _ ha (Machine.runs_takeFramePayload (G.arcsWord D) rs)
  have hR := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_keepFrameContext (setWord R) (setWord S))
  have hS := Machine.runs_compose _ _ _ _ _ hr (Machine.runs_takeFramePayload (setWord R) (setWord S))
  have hLeft := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hh (Machine.runs_pairOutput _ _ w _ _ hD hR))
    (runs_allDirectedReach G D R)
  have hRight := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hh (Machine.runs_pairOutput _ _ w _ _ hD hS))
    (runs_allDirectedReach G D S)
  have hBoth := Machine.runs_zipMasks (· || ·) (setWord R) (setWord S) (by simp [setWord])
  rw [zipMasks_setWord (· || ·) R S (R ∪ S) (by simp [Bool.decide_or])] at hBoth
  have hb := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hR hS) hBoth
  have hAll := Machine.runs_indexedAll eraseThenReach (G.m+G.m) (fullReachInput G D (R ∪ S)) _
    (runs_eraseThenReach G D (R ∪ S))
  have hPrep := Machine.runs_pairOutput _ _ w _ _ hm (Machine.runs_pairOutput _ _ w _ _ hh (Machine.runs_pairOutput _ _ w _ _ hD hb))
  have hCheck := Machine.runs_compose _ _ _ _ _ hPrep hAll
  have hTest := Machine.runs_andQuery _ _ hLeft (Machine.runs_andQuery _ _ hRight hCheck)
  have he : (∀ i : Fin (G.m+G.m), G.directedReach (D.erase (G.bidirectedArc i)) (R ∪ S) = univ) ↔
      ∀ a : Arc G, G.directedReach (D.erase a) (R ∪ S) = univ :=
    ⟨fun k a => by simpa only [Equiv.apply_symm_apply] using k (G.bidirectedArc.symm a),fun k i => k (G.bidirectedArc i)⟩
  have hProp : (G.directedReach D R = univ ∧ G.directedReach D S = univ ∧
      ∀ i : Fin (G.m+G.m), G.directedReach (D.erase (G.bidirectedArc i)) (R ∪ S) = univ) ↔ CanExtendRootedPair G D R S :=
    (and_congr Iff.rfl (and_congr Iff.rfl he)).trans (G.canExtend_iff_reach D R S).symm
  simpa only [Machine.checkPairExtension,← Bool.decide_and,hProp] using hTest

end BoundedWeights
