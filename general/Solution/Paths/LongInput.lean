module

public import Solution.Paths.ChainEncoding
import Solution.Graph.DegreeEncoding
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphHeader
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.IndexedBatches
import Solution.Machines.MaskExtremes
import Solution.Machines.MaskOperations
import Solution.Machines.WordTransforms

/-! Read the old paths and connectors, and choose a deterministic endpoint of their spanning path. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS

open Graph

private def annotatedPathWord (G : Graph) (F J X : Edges G) : Word :=
  frameFields [graphWord G,setWord F,setWord J,setWord (F ∪ J)] (setWord X)

private noncomputable def parseLongInput : Machine :=
  let m := Machine.edgeCount
  let first := (m.pairOutput Machine.dropGraph).compose Machine.frameCountedPrefix
  let second := (m.pairOutput (first.compose Machine.takeFramePayload)).compose Machine.frameCountedPrefix
  let F := first.compose Machine.keepFrameContext
  let J := second.compose Machine.keepFrameContext
  let T := (F.pairOutput J).compose (Machine.zipMasks Bool.or)
  let X := second.compose Machine.takeFramePayload
  Machine.graphPrefix.pairOutput (F.pairOutput (J.pairOutput (T.pairOutput X)))

private theorem runs_parseLongInput (G : Graph) (F J X : Edges G) :
    parseLongInput.runs (graphWord G ++ setWord F ++ setWord J ++ setWord X) (annotatedPathWord G F J X) := by
  let second := setWord J ++ setWord X
  let tail := setWord F ++ second
  let w := graphWord G ++ tail
  have hm := Machine.runs_edgeCount G tail
  have ht := Machine.runs_dropGraph G tail
  have hg := Machine.runs_graphPrefix G tail
  have h₁ := Machine.runs_frameCountedPrefix (setWord F) second
  rw [show (setWord F).length = G.m by simp [setWord]] at h₁
  have hFirst := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm ht) h₁
  have hF := Machine.runs_compose _ _ _ _ _ hFirst (Machine.runs_keepFrameContext (setWord F) second)
  have htail := Machine.runs_compose _ _ _ _ _ hFirst (Machine.runs_takeFramePayload (setWord F) second)
  have h₂ := Machine.runs_frameCountedPrefix (setWord J) (setWord X)
  rw [show (setWord J).length = G.m by simp [setWord]] at h₂
  have hSecond := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hm htail) h₂
  have hJ := Machine.runs_compose _ _ _ _ _ hSecond (Machine.runs_keepFrameContext (setWord J) (setWord X))
  have hX := Machine.runs_compose _ _ _ _ _ hSecond (Machine.runs_takeFramePayload (setWord J) (setWord X))
  have hZ := Machine.runs_zipMasks Bool.or (setWord F) (setWord J) (by simp [setWord])
  rw [zipMasks_setWord Bool.or F J (F ∪ J) (by simp [Bool.decide_or])] at hZ
  have hT := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hF hJ) hZ
  simpa only [parseLongInput,w,tail,second,annotatedPathWord,frameFields,List.foldr_cons,List.foldr_nil,List.append_assoc] using
    Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hF
      (Machine.runs_pairOutput _ _ w _ _ hJ (Machine.runs_pairOutput _ _ w _ _ hT hX)))

private noncomputable def checkDegreeEndpoint : Machine :=
  let v := Machine.frameField 0
  let graph := Machine.frameField 1
  let mask := Machine.frameField 4
  (v.pairOutput (graph.pairOutput mask)).compose Machine.degreeAtMostOne

private theorem runs_checkDegreeEndpoint (G : Graph) (F J X : Edges G) (v : V G) :
    checkDegreeEndpoint.runs (frameWord (List.replicate v.val true) (annotatedPathWord G F J X))
      [decide (G.degree (F ∪ J) v ≤ 1)] := by
  let fields := [List.replicate v.val true,graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  let w := frameWord (List.replicate v.val true) (annotatedPathWord G F J X)
  have hv := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord X) 4 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate v.val true) at hv
  change (Machine.frameField 1).runs w (graphWord G) at hg
  change (Machine.frameField 4).runs w (setWord (F ∪ J)) at ht
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hv
    (Machine.runs_pairOutput _ _ w _ _ hg ht)) (Machine.runs_degreeAtMostOne G (F ∪ J) v)

private noncomputable def makeLongContext : Machine :=
  let graph := Machine.frameField 0
  let count := graph.compose Machine.takeUnaryPrefix
  let candidates := (count.pairOutput Machine.identityWord).compose (Machine.indexedBatch checkDegreeEndpoint)
  let root := candidates.compose (Machine.maskExtremum false)
  let fields := Machine.frameOutputs [root,graph,Machine.frameField 1,Machine.frameField 2,Machine.frameField 3]
  fields.pairOutput (Machine.dropFrameFields 4)

private theorem runs_makeLongContext (G : Graph) (F J X : Edges G) (hT : G.tree (F ∪ J)) (hp : G.paths (F ∪ J))
    (hn : 0 < G.n) : ∃ r : V G, G.ChainOrder (F ∪ J) r ∧
      makeLongContext.runs (annotatedPathWord G F J X) (frameWord (chainContextWord G F J r) (setWord X)) := by
  let w := annotatedPathWord G F J X
  let fields := [graphWord G,setWord F,setWord J,setWord (F ∪ J)]
  let S := (univ : Shore G).filter fun v => G.degree (F ∪ J) v ≤ 1
  have hg := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hf := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have hj := Machine.runs_frameField fields (setWord X) 2 (by simp [fields])
  have ht := Machine.runs_frameField fields (setWord X) 3 (by simp [fields])
  have hx := Machine.runs_dropFrameFields fields (setWord X) 4 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hg
  change (Machine.frameField 1).runs w (setWord F) at hf
  change (Machine.frameField 2).runs w (setWord J) at hj
  change (Machine.frameField 3).runs w (setWord (F ∪ J)) at ht
  change (Machine.dropFrameFields 4).runs w (setWord X) at hx
  have hN : Machine.takeUnaryPrefix.runs (graphWord G) (List.replicate G.n true) := by
    simp only [graphWord,List.append_assoc,List.singleton_append]
    exact Machine.runs_takeUnaryPrefix G.n _
  have hc := Machine.runs_compose _ _ _ _ _ hg hN
  have hb := Machine.runs_indexedBatch checkDegreeEndpoint G.n w (fun v => [decide (G.degree (F ∪ J) v ≤ 1)])
    (runs_checkDegreeEndpoint G F J X)
  rw [flatten_ofFn_singleton] at hb
  have hS : (Machine.indexedBatch checkDegreeEndpoint).runs (frameWord (List.replicate G.n true) w) (setWord S) := by
    simpa only [setWord,S,mem_filter,mem_univ,true_and] using hb
  obtain ⟨v,hv⟩ := G.chain_has_endpoint hT hp hn
  have hnonempty : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨r,hr,_,hroot⟩ := Machine.runs_maskExtremum false S hnonempty
  have hroots := Machine.runs_compose _ _ _ _ _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_identityWord w)) hS) hroot
  have hpack := Machine.runs_frameOutputs w _ _ (.cons hroots (.cons hg (.cons hf (.cons hj (.cons ht .nil)))))
  exact ⟨r,G.chain_order hT hp r (mem_filter.mp hr).2,Machine.runs_pairOutput _ _ w _ _ hpack hx⟩

noncomputable def Machine.longContext : Machine := parseLongInput.compose makeLongContext

theorem Machine.runs_longContext (G : Graph) (F J X : Edges G) (hT : G.tree (F ∪ J)) (hp : G.paths (F ∪ J))
    (hn : 0 < G.n) : ∃ r : V G, G.ChainOrder (F ∪ J) r ∧
      Machine.longContext.runs (graphWord G ++ setWord F ++ setWord J ++ setWord X)
        (frameWord (chainContextWord G F J r) (setWord X)) := by
  obtain ⟨r,hr,h⟩ := runs_makeLongContext G F J X hT hp hn
  exact ⟨r,hr,Machine.runs_compose _ _ _ _ _ (runs_parseLongInput G F J X) h⟩

end WeightedECSS
