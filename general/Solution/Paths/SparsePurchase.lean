module

public import Solution.Paths.SparseCardinality
import Solution.Paths.PruneQuery
import Solution.Graph.DegreeEncoding
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.CountedWords
import Solution.Machines.FrameFields
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.UnaryIndices
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Run the two deletion passes and return the retained link mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private def purchaseState (G : Graph) (P Y : Edges G) : Word :=
  frameFields [graphWord G,setWord P] (setWord Y)

private noncomputable def purchaseStep (regular : Bool) : Machine :=
  let state := Machine.keepFrameContext
  let e := Machine.takeFramePayload.compose Machine.takeUnaryPrefix
  let G := state.compose (Machine.frameField 0)
  let P := state.compose (Machine.frameField 1)
  let Y := state.compose (Machine.dropFrameFields 2)
  let ends := (e.pairOutput G).compose Machine.edgeEndpointsAt
  let u := ends.compose Machine.keepFrameContext
  let v := ends.compose Machine.takeFramePayload
  let smaller := (e.pairOutput Y).compose Machine.eraseMaskBit
  let args := u.pairOutput (v.pairOutput (G.pairOutput (P.pairOutput smaller)))
  let test := args.compose (Machine.pathPruneQuery regular)
  G.pairOutput (P.pairOutput (test.chooseQuery smaller Y))

private theorem runs_purchaseStep (G : Graph) (P Y : Edges G) (regular : Bool) (e : E G)
    (hd : Disjoint P Y) : (purchaseStep regular).runs (frameWord (purchaseState G P Y) (unaryIndexWord e.val))
      (purchaseState G P (G.prunePathLink P regular Y e)) := by
  let state := purchaseState G P Y
  let label := unaryIndexWord e.val
  let w := frameWord state label
  let fields := [graphWord G,setWord P]
  have hs := Machine.runs_keepFrameContext state label
  have hl := Machine.runs_takeFramePayload state label
  have hg := Machine.runs_frameField fields (setWord Y) 0 (by simp [fields])
  have hp := Machine.runs_frameField fields (setWord Y) 1 (by simp [fields])
  have hy := Machine.runs_dropFrameFields fields (setWord Y) 2 (by simp [fields])
  change (Machine.frameField 0).runs state (graphWord G) at hg
  change (Machine.frameField 1).runs state (setWord P) at hp
  change (Machine.dropFrameFields 2).runs state (setWord Y) at hy
  have hG := Machine.runs_compose _ _ _ _ _ hs hg
  have hP := Machine.runs_compose _ _ _ _ _ hs hp
  have hY := Machine.runs_compose _ _ _ _ _ hs hy
  have hprefix : Machine.takeUnaryPrefix.runs label (List.replicate e.val true) := by
    simpa only [label,unaryIndexWord] using Machine.runs_takeUnaryPrefix e.val []
  have he := Machine.runs_compose _ _ _ _ _ hl hprefix
  have hends := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hG)
    (Machine.runs_edgeEndpointsAt G e)
  let u := List.replicate (G.ends e).1.val true
  let v := List.replicate (G.ends e).2.val true
  have hu := Machine.runs_compose _ _ _ _ _ hends (Machine.runs_keepFrameContext u v)
  have hv := Machine.runs_compose _ _ _ _ _ hends (Machine.runs_takeFramePayload u v)
  have hsmall := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ he hY)
    (Machine.runs_eraseMaskBit Y e)
  have hargs := Machine.runs_pairOutput _ _ w _ _ hu (Machine.runs_pairOutput _ _ w _ _ hv
    (Machine.runs_pairOutput _ _ w _ _ hG (Machine.runs_pairOutput _ _ w _ _ hP hsmall)))
  have ht := Machine.runs_compose _ _ _ _ _ hargs (Machine.runs_pathPruneQuery G P Y regular e hd)
  have hout := Machine.runs_chooseQuery _ _ _ (out := setWord (G.prunePathLink P regular Y e)) ht
    (fun h => by simpa only [prunePathLink,ite_eq_left (of_decide_eq_true h)] using hsmall)
    (fun h => by simpa only [prunePathLink,ite_eq_right (of_decide_eq_false h)] using hY)
  exact Machine.runs_pairOutput _ _ w _ _ hG (Machine.runs_pairOutput _ _ w _ _ hP hout)

private theorem purchaseTrace (G : Graph) (P Y : Edges G) (regular : Bool) (ls : List (E G))
    (hd : Disjoint P Y) : WidthPreservingWordFold (purchaseStep regular) (purchaseState G P Y)
      (ls.map fun e => unaryIndexWord e.val) (purchaseState G P (ls.foldl (G.prunePathLink P regular) Y)) := by
  induction ls generalizing Y with
  | nil => exact .nil _
  | cons e ls ih =>
    refine .cons (runs_purchaseStep G P Y regular e hd) ?_ (ih _ (hd.mono_right (G.prunePathLink_subset _ _ _ _)))
    simp [purchaseState,frameFields,frameWord_length,setWord]

private noncomputable def purchasePass (regular : Bool) : Machine :=
  let labels := ((Machine.frameField 0).compose Machine.edgeCount).compose Machine.listUnaryIndices
  (Machine.identityWord.pairOutput labels).compose (Machine.foldWords (purchaseStep regular))

private theorem runs_purchasePass (G : Graph) (P Y : Edges G) (regular : Bool) (hd : Disjoint P Y) :
    (purchasePass regular).runs (purchaseState G P Y)
      (purchaseState G P ((List.finRange G.m).foldl (G.prunePathLink P regular) Y)) := by
  let w := purchaseState G P Y
  have hg := Machine.runs_frameField [graphWord G,setWord P] (setWord Y) 0 (by simp)
  change (Machine.frameField 0).runs w (graphWord G) at hg
  have hn := Machine.runs_edgeCount G []
  rw [List.append_nil] at hn
  have hlen := Machine.runs_compose _ _ _ _ _ hg hn
  have hL := Machine.runs_listUnaryIndices G.m
  have heq : (List.range G.m).map unaryIndexWord = (List.finRange G.m).map (fun e => unaryIndexWord e.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [heq] at hL
  have hlabels := Machine.runs_compose _ _ _ _ _ hlen hL
  have hf := Machine.runs_foldWords _ _ _ _ (purchaseTrace G P Y regular (List.finRange G.m) hd)
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ (Machine.runs_identityWord w) hlabels) hf

private noncomputable def preparePurchase : Machine :=
  Machine.graphPrefix.pairOutput ((Machine.edgeCount.pairOutput Machine.dropGraph).compose Machine.frameCountedPrefix)

private theorem runs_preparePurchase (G : Graph) (P X : Edges G) :
    preparePurchase.runs (graphWord G ++ setWord P ++ setWord X) (purchaseState G P X) := by
  let tail := setWord P ++ setWord X
  let input := graphWord G ++ tail
  have h := Machine.runs_frameCountedPrefix (setWord P) (setWord X)
  simp only [setWord,List.length_ofFn] at h
  change Machine.frameCountedPrefix.runs (frameWord (List.replicate G.m true) tail)
    (frameWord (setWord P) (setWord X)) at h
  have hMasks := Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ input _ _ (Machine.runs_edgeCount G tail) (Machine.runs_dropGraph G tail)) h
  simpa only [preparePurchase,input,tail,purchaseState,frameFields,List.foldr_cons,List.foldr_nil,List.append_assoc]
    using Machine.runs_pairOutput _ _ input _ _ (Machine.runs_graphPrefix G tail) hMasks

noncomputable def Machine.sparsePathPurchase : Machine :=
  preparePurchase.compose ((purchasePass false).compose ((purchasePass true).compose (Machine.dropFrameFields 2)))

theorem Machine.runs_sparsePathPurchase (G : Graph) (P X : Edges G) (hd : Disjoint P X) :
    Machine.sparsePathPurchase.runs (graphWord G ++ setWord P ++ setWord X) (setWord (G.retainedPathLinks P X)) := by
  let Q := (List.finRange G.m).foldl (G.prunePathLink P false) X
  let Y := G.retainedPathLinks P X
  have hQ := runs_purchasePass G P X false hd
  have hY := runs_purchasePass G P Q true (hd.mono_right (G.prunePathPass_subset _ _ _ _))
  have hout := Machine.runs_dropFrameFields [graphWord G,setWord P] (setWord Y) 2 (by simp)
  change (Machine.dropFrameFields 2).runs (purchaseState G P Y) (setWord Y) at hout
  exact Machine.runs_compose _ _ _ _ _ (runs_preparePurchase G P X) (Machine.runs_compose _ _ _ _ _ hQ
    (Machine.runs_compose _ _ _ _ _ hY hout))

theorem sparse_path_purchase : ∃ M : Machine, ∀ (G : Graph) (P X : Edges G),
    G.paths P → (∀ e ∈ X, ¬ G.joined P (G.ends e).1 (G.ends e).2) →
    (∀ u v, G.joined (P ∪ X) u v) →
    ∃ Y ⊆ X, M.runs (graphWord G ++ setWord P ++ setWord X) (setWord Y) ∧
      Y.card ≤ 2 * ((G.components P).card - 1) ∧
      ∀ e ∈ X \ Y, let (u,v) := G.ends e
        (∀ S, G.separates S u v → G.cut P S = ∅ → 2 ≤ (G.cut Y S).card) ∧
        (G.degree P u ≤ 1 → G.degree P v ≤ 1 → G.robust (P ∪ Y) u v) := by
  refine ⟨Machine.sparsePathPurchase, ?_⟩
  intro G P X hp hx _
  let Y := G.retainedPathLinks P X
  have hd : Disjoint P X := disjoint_left.mpr fun e hp hx' => hx e hx' (G.joined_of_mem hp)
  have hs := G.retainedPathLinks_spec P X hx
  refine ⟨Y,hs.1,Machine.runs_sparsePathPurchase G P X hd,G.retainedPathLinks_card P X hp hx,?_⟩
  intro e he
  have h := hs.2.1 e he
  change (∀ S, G.separates S (G.ends e).1 (G.ends e).2 → G.cut P S = ∅ → 2 ≤ (G.cut Y S).card) ∧
    (G.degree P (G.ends e).1 ≤ 1 → G.degree P (G.ends e).2 ≤ 1 → G.protectedLabel (P ∪ Y) e)
  exact ⟨fun S hsep hP => h.1 S ((G.mem_cut_iff _ _ _).mpr ⟨mem_univ _,fun hh => hsep.2 (hh.mp hsep.1)⟩) hP,
    fun hl hr => h.2 ⟨hl,hr⟩⟩

end WeightedECSS
