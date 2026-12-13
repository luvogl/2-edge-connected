module

public import Solution.Paths.LocalPiecePurchase
public import Solution.Paths.WorkingInput
import Solution.Graph.Connectivity
import Solution.Graph.DegreeEncoding
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryLookups
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms
import Solution.Paths.InducedMask
import Mathlib.Tactic

/-! Run the local purchases on the open pieces and accumulate the three output masks. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private noncomputable def emptyPurchases : Machine :=
  let zeros := Machine.mapWord (fun _ => [false]) []
  zeros.pairOutput (zeros.pairOutput zeros)

private theorem runs_emptyPurchases (G : Graph) :
    emptyPurchases.runs (List.replicate G.m true) (piecePurchasesWord (G := G) ∅ ∅ ∅) := by
  let w := List.replicate G.m true
  let z := setWord (∅ : Edges G)
  have heq : w.flatMap (fun _ => [false]) ++ [] = z := by
    simp [z,w,setWord,List.ofFn_const,List.flatMap_replicate,List.flatten_replicate_singleton]
  have hz := Machine.runs_mapWord (fun _ => [false]) [] w
  rw [heq] at hz
  exact Machine.runs_pairOutput _ _ _ _ _ hz (Machine.runs_pairOutput _ _ _ _ _ hz hz)

private noncomputable def openPurchaseRow : Machine :=
  let i := Machine.frameField 0
  let G := Machine.frameField 1
  let g := Machine.frameField 2
  let P := Machine.frameField 3
  let J := Machine.frameField 4
  let rows := Machine.frameField 6
  let X := Machine.dropFrameFields 7
  let row := (i.pairOutput rows).compose Machine.batchAt
  let C := row.compose Machine.keepFrameContext
  let openBit := (row.compose Machine.takeFramePayload).negateBit
  let induced := (G.pairOutput (J.pairOutput C)).compose Machine.induceEdgeMask
  let hasConnector := induced.compose Machine.anyBit
  let args := C.pairOutput (G.pairOutput (g.pairOutput (P.pairOutput (J.pairOutput X))))
  let empty := (G.compose Machine.edgeCount).compose emptyPurchases
  ((openBit.andQuery hasConnector).chooseQuery (args.compose Machine.localPiecePurchase) empty).compose Machine.frameEntry

private theorem runs_openPurchaseRow (G : Graph) (g : Guide G) (F X R J : Edges G) (U : Finset (Shore G))
    (_h : G.provisional F X R J U) (v : V G) (H A B : Shore G → Edges G)
    (hM : ∀ C ∈ G.usedOpenPieces (F \ R) J, Machine.localPiecePurchase.runs
      (localPieceInput G g (F \ R) J X C) (piecePurchasesWord (H C) (A C) (B C)))
    (hz : ∀ C ∉ G.usedOpenPieces (F \ R) J, H C = ∅ ∧ A C = ∅ ∧ B C = ∅) :
    let C := G.component ((F \ R) ∪ J) v
    openPurchaseRow.runs (frameWord (List.replicate v.val true) (workingInput G g (F \ R) J X))
      (batchEntryWord (piecePurchasesWord (H C) (A C) (B C))) := by
  let P := F \ R
  let T := P ∪ J
  let i := List.replicate v.val true
  let C := G.component T v
  let cols := [i,graphWord G,guideWord g,setWord P,setWord J,setWord T,pieceRowsWord G P J]
  let w := frameFields cols (setWord X)
  let out := piecePurchasesWord (H C) (A C) (B C)
  have hi := Machine.runs_frameField cols (setWord X) 0 (by simp [cols])
  have hg := Machine.runs_frameField cols (setWord X) 1 (by simp [cols])
  have hy := Machine.runs_frameField cols (setWord X) 2 (by simp [cols])
  have hp := Machine.runs_frameField cols (setWord X) 3 (by simp [cols])
  have hj := Machine.runs_frameField cols (setWord X) 4 (by simp [cols])
  have hr := Machine.runs_frameField cols (setWord X) 6 (by simp [cols])
  have hx := Machine.runs_dropFrameFields cols (setWord X) 7 (by simp [cols])
  change (Machine.frameField 0).runs w i at hi
  change (Machine.frameField 1).runs w (graphWord G) at hg
  change (Machine.frameField 2).runs w (guideWord g) at hy
  change (Machine.frameField 3).runs w (setWord P) at hp
  change (Machine.frameField 4).runs w (setWord J) at hj
  change (Machine.frameField 6).runs w (pieceRowsWord G P J) at hr
  change (Machine.dropFrameFields 7).runs w (setWord X) at hx
  have hget := Machine.runs_batchAt (List.ofFn (pieceRowWord G P J)) v.val (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at hget
  have hrow := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hi hr) hget
  let flag := [decide (C ∈ G.closedPieces P J)]
  have hc := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_keepFrameContext (setWord C) flag)
  have hclosed := Machine.runs_compose _ _ _ _ _ hrow (Machine.runs_takeFramePayload (setWord C) flag)
  have hopen := Machine.runs_negateBit _ hclosed
  have hiJ := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hj hc)) (Machine.runs_induceEdgeMask G J C)
  have han := Machine.runs_anyBit (setWord (G.internal J C))
  have hany : (setWord (G.internal J C)).any id = decide (G.internal J C).Nonempty := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,decide_eq_true_eq]
    simp only [setWord,List.mem_ofFn,id_eq,Finset.Nonempty]
    constructor
    · rintro ⟨a,⟨j,rfl⟩,ha⟩
      exact ⟨j,of_decide_eq_true ha⟩
    · rintro ⟨j,hj⟩
      exact ⟨_,⟨j,rfl⟩,decide_eq_true hj⟩
  rw [hany] at han
  have hhas := Machine.runs_compose _ _ _ _ _ hiJ han
  have hsel := Machine.runs_andQuery _ _ hopen hhas
  have hcomp : C ∈ G.components (P ∪ J) := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩
  have hbo : (!decide (C ∈ G.closedPieces P J) && decide (G.internal J C).Nonempty) =
      decide (C ∈ G.usedOpenPieces P J) := by
    rw [← decide_not,← Bool.decide_and]
    apply decide_eq_decide.mpr
    simp only [usedOpenPieces,closedPieces,mem_filter,mem_sdiff,hcomp,true_and,not_not]
  rw [hbo] at hsel
  have hargs := Machine.runs_pairOutput _ _ w _ _ hc
    (Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hy
      (Machine.runs_pairOutput _ _ w _ _ hp (Machine.runs_pairOutput _ _ w _ _ hj hx))))
  have hcount := Machine.runs_edgeCount G []
  rw [List.append_nil] at hcount
  have he := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hg hcount) (runs_emptyPurchases G)
  have hframe : Machine.frameEntry.runs out (batchEntryWord out) := by
    simpa only [batchEntryWord,frameWord,List.append_nil] using Machine.runs_frameEntry out
  change openPurchaseRow.runs w (batchEntryWord out)
  unfold openPurchaseRow
  refine Machine.runs_compose _ _ _ _ _ (Machine.runs_chooseQuery _ _ _ hsel ?_ ?_) hframe
  · intro hm
    exact Machine.runs_compose _ _ _ _ _ hargs (hM C (of_decide_eq_true hm))
  · intro hm
    obtain ⟨hh,ha,hb⟩ := hz C (of_decide_eq_false hm)
    simpa only [out,hh,ha,hb] using he

private noncomputable def mergePurchases : Machine :=
  let accum := Machine.keepFrameContext
  let row := Machine.takeFramePayload
  let merge (field : Machine) := ((accum.compose field).pairOutput (row.compose field)).compose (Machine.zipMasks Bool.or)
  (merge (Machine.frameField 0)).pairOutput
    ((merge (Machine.frameField 1)).pairOutput (merge (Machine.dropFrameFields 2)))

private theorem runs_mergePurchases (G : Graph) (H A B H' A' B' : Edges G) :
    mergePurchases.runs (frameWord (piecePurchasesWord H A B) (piecePurchasesWord H' A' B'))
      (piecePurchasesWord (H ∪ H') (A ∪ A') (B ∪ B')) := by
  let s := piecePurchasesWord H A B
  let r := piecePurchasesWord H' A' B'
  let w := frameWord s r
  have hs := Machine.runs_keepFrameContext s r
  have hr := Machine.runs_takeFramePayload s r
  have hmerge (M : Machine) (D D' : Edges G) (hD : M.runs s (setWord D)) (hD' : M.runs r (setWord D')) :
      (((Machine.keepFrameContext.compose M).pairOutput (Machine.takeFramePayload.compose M)).compose
        (Machine.zipMasks Bool.or)).runs w (setWord (D ∪ D')) := by
    have hz := Machine.runs_zipMasks Bool.or (setWord D) (setWord D') (by simp [setWord])
    rw [zipMasks_setWord Bool.or D D' (D ∪ D') (by simp [Bool.decide_or])] at hz
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _
      (Machine.runs_compose _ _ _ _ _ hs hD) (Machine.runs_compose _ _ _ _ _ hr hD')) hz
  have hh := hmerge (Machine.frameField 0) H H'
    (Machine.runs_frameField [setWord H,setWord A] (setWord B) 0 (by simp))
    (Machine.runs_frameField [setWord H',setWord A'] (setWord B') 0 (by simp))
  have ha := hmerge (Machine.frameField 1) A A'
    (Machine.runs_frameField [setWord H,setWord A] (setWord B) 1 (by simp))
    (Machine.runs_frameField [setWord H',setWord A'] (setWord B') 1 (by simp))
  have hb := hmerge (Machine.dropFrameFields 2) B B'
    (Machine.runs_dropFrameFields [setWord H,setWord A] (setWord B) 2 (by simp))
    (Machine.runs_dropFrameFields [setWord H',setWord A'] (setWord B') 2 (by simp))
  exact Machine.runs_pairOutput _ _ w _ _ hh (Machine.runs_pairOutput _ _ w _ _ ha hb)

private theorem runs_foldPurchases (G : Graph) (H A B : V G → Edges G) (ls : List (V G)) (P Q R : Edges G) :
    (Machine.foldWords mergePurchases).runs
      (frameWord (piecePurchasesWord P Q R) (wordBatch (ls.map fun v => piecePurchasesWord (H v) (A v) (B v))))
      (piecePurchasesWord (P ∪ ls.toFinset.biUnion H) (Q ∪ ls.toFinset.biUnion A) (R ∪ ls.toFinset.biUnion B)) := by
  apply Machine.runs_foldWords
  induction ls generalizing P Q R with
  | nil => simpa only [List.toFinset_nil,Finset.biUnion_empty,union_empty,List.map_nil] using
      WordFoldTrace.nil (piecePurchasesWord P Q R)
  | cons v ls ih =>
    have hlen (D E L : Edges G) : (piecePurchasesWord D E L).length = 5*G.m+2 := by
      change (frameWord (setWord D) (frameWord (setWord E) (setWord L))).length = _
      simp only [frameWord_length,setWord,List.length_ofFn]
      omega
    have he (D : V G → Edges G) (P : Edges G) :
        P ∪ (v::ls).toFinset.biUnion D = (P ∪ D v) ∪ ls.toFinset.biUnion D := by
      rw [List.toFinset_cons,biUnion_insert,union_assoc]
    rw [he H P,he A Q,he B R,List.map_cons]
    exact .cons (runs_mergePurchases G P Q R (H v) (A v) (B v)) (by simp only [hlen]) (ih _ _ _)

noncomputable def Machine.openPiecePurchase : Machine :=
  let graph := Machine.frameField 0
  let n := graph.compose Machine.takeUnaryPrefix
  let empty := (graph.compose Machine.edgeCount).compose emptyPurchases
  let rows := ((n.pairOutput Machine.identityWord).compose (Machine.indexedBatch openPurchaseRow))
  (empty.pairOutput rows).compose (Machine.foldWords mergePurchases)

set_option maxHeartbeats 850000 in
theorem Machine.runs_openPiecePurchase (G : Graph) (g : Guide G) (F X R J : Edges G) (U : Finset (Shore G))
    (h : G.provisional F X R J U) (hy : ∀ e ∈ X, 0 ≤ realPoint g e) :
    let I := G.usedOpenPieces (F \ R) J
    ∃ H A B : Shore G → Edges G,
      (∀ C ∈ I, PiecePurchases G g (F \ R) J X C (H C) (A C) (B C)) ∧
      Machine.openPiecePurchase.runs (workingInput G g (F \ R) J X)
        (piecePurchasesWord (I.biUnion H) (I.biUnion A) (I.biUnion B)) := by
  let P := F \ R
  let I := G.usedOpenPieces P J
  let fields := [graphWord G,guideWord g,setWord P,setWord J,setWord (P ∪ J),pieceRowsWord G P J]
  let w := workingInput G g P J X
  have hex (C : Shore G) : ∃ H A B,
      (C ∈ I → Machine.localPiecePurchase.runs (localPieceInput G g P J X C) (piecePurchasesWord H A B) ∧
        PiecePurchases G g P J X C H A B) ∧ (C ∉ I → H = ∅ ∧ A = ∅ ∧ B = ∅) := by
    by_cases hC : C ∈ I
    · obtain ⟨H,A,B,hM,hQ⟩ := Machine.runs_localPiecePurchase G g F X R J U h hy C hC
      exact ⟨H,A,B,fun _ => ⟨hM,hQ⟩,fun hn => (hn hC).elim⟩
    · exact ⟨∅,∅,∅,fun hc => (hC hc).elim,fun _ => ⟨rfl,rfl,rfl⟩⟩
  choose H A B hsel using hex
  refine ⟨H,A,B,fun C hc => ((hsel C).1 hc).2,?_⟩
  have hg := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  have hnv : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simpa only [graphWord,List.append_assoc,List.cons_append,List.nil_append] using Machine.runs_takeUnaryPrefix G.n _
  have hn := Machine.runs_compose _ _ _ _ _ hg hnv
  have hcnt := Machine.runs_edgeCount G []
  rw [List.append_nil] at hcnt
  have hz := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hg hcnt) (runs_emptyPurchases G)
  let C (v : V G) := G.component (P ∪ J) v
  let row (v : V G) := piecePurchasesWord (H (C v)) (A (C v)) (B (C v))
  have hb := Machine.runs_indexedBatch openPurchaseRow G.n w (fun v => batchEntryWord (row v))
    (fun v => runs_openPurchaseRow G g F X R J U h v H A B (fun C hc => ((hsel C).1 hc).1) (fun C => (hsel C).2))
  have hb' : (Machine.indexedBatch openPurchaseRow).runs (frameWord (List.replicate G.n true) w)
      (wordBatch ((List.finRange G.n).map row)) := by
    simpa only [List.ofFn_eq_map,List.flatten_eq_flatMap,List.flatMap_map,id_eq,wordBatch,Function.comp_def] using hb
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hn (Machine.runs_identityWord w)) hb'
  have hfold := runs_foldPurchases G (H ∘ C) (A ∘ C) (B ∘ C) (List.finRange G.n) ∅ ∅ ∅
  have heq (D : Shore G → Edges G) (he : ∀ C ∉ I, D C = ∅) :
      ∅ ∪ (List.finRange G.n).toFinset.biUnion (D ∘ C) = I.biUnion D := by
    ext e
    simp only [empty_union,mem_biUnion,Function.comp_apply]
    constructor
    · rintro ⟨v,_,heV⟩
      by_cases hc : C v ∈ I
      · exact ⟨C v,hc,heV⟩
      · exact (notMem_empty e (he (C v) hc ▸ heV)).elim
    · rintro ⟨W,hW,heW⟩
      obtain ⟨v,hv⟩ := (G.mem_components_iff _ _).mp (mem_filter.mp (mem_filter.mp hW).1).1
      refine ⟨v,List.mem_toFinset.mpr (List.mem_finRange v),?_⟩
      change e ∈ D (G.component (P ∪ J) v)
      rw [hv]
      exact heW
  rw [heq H (fun C hc => ((hsel C).2 hc).1),heq A (fun C hc => ((hsel C).2 hc).2.1),
    heq B (fun C hc => ((hsel C).2 hc).2.2)] at hfold
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hz hr) hfold

end WeightedECSS
