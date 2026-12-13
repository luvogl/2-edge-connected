module

public import Solution.Paths.PieceTables
import Solution.Ascending.ResetInput
import Solution.Machines.Composition
import Solution.Machines.CountedWords
import Solution.Machines.FrameOperations
import Solution.Machines.GraphPrefix
import Solution.Machines.GraphRows
import Solution.Machines.MaskOperations
import Solution.Machines.TrimSuffix
import Solution.Machines.UnaryLookups

/-! Decode the guide and masks and compute the shared working-component table. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

@[expose] def pathsAndCyclesInput (G : Graph) (g : Guide G) (F X R J : Edges G) (U : Finset (Shore G)) : Word :=
  graphWord G ++ guideWord g ++ setWord F ++ setWord X ++ setWord R ++ setWord J ++ familyWord U

@[expose] def workingInput (G : Graph) (g : Guide G) (P J X : Edges G) : Word :=
  frameFields [graphWord G,guideWord g,setWord P,setWord J,setWord (P ∪ J),pieceRowsWord G P J] (setWord X)

private noncomputable def cutOffGuide : Machine :=
  let width := Machine.edgeCount
  let body := Machine.dropGraph
  let after := (width.pairOutput body).compose Machine.dropRatWords
  let guide := (after.pairOutput body).compose Machine.trimSuffix
  width.pairOutput (guide.pairOutput after)

private theorem runs_cutOffGuide (G : Graph) (g : Guide G) (suffix : Word) :
    cutOffGuide.runs (graphWord G ++ (guideWord g ++ suffix))
      (frameFields [List.replicate G.m true,guideWord g] suffix) := by
  let tail := guideWord g ++ suffix
  let w := graphWord G ++ tail
  have hc := Machine.runs_edgeCount G tail
  have hd := Machine.runs_dropGraph G tail
  have h := Machine.runs_dropRatWords (List.ofFn g) suffix G.m (by simp)
  rw [show (List.ofFn g).drop G.m = [] by simp,List.flatMap_nil,List.nil_append] at h
  have hg : Machine.dropRatWords.runs (frameWord (List.replicate G.m true) tail) suffix := by
    simpa only [tail,guideWord_flatMap,List.length_ofFn] using h
  have ha := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hc hd) hg
  have hG := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ ha hd)
    (Machine.runs_trimSuffix suffix (guideWord g) suffix rfl)
  exact Machine.runs_pairOutput _ _ w _ _ hc (Machine.runs_pairOutput _ _ w _ _ hG ha)

private noncomputable def readWorkingMasks : Machine :=
  let width := Machine.frameField 0
  let body := Machine.dropFrameFields 2
  let tail (M : Machine) := (width.pairOutput M).compose Machine.dropCountedPrefix
  let head (M : Machine) := (width.pairOutput M).compose Machine.takeCountedPrefix
  let F := head body
  let X := head (tail body)
  let R := head (tail (tail body))
  let J := head (tail (tail (tail body)))
  let P := (F.pairOutput R).compose (Machine.zipMasks fun a b => a && !b)
  (Machine.frameField 1).pairOutput (P.pairOutput (J.pairOutput X))

private theorem runs_readWorkingMasks (G : Graph) (g : Guide G) (F X R J : Edges G) (suffix : Word) :
    readWorkingMasks.runs (frameFields [List.replicate G.m true,guideWord g]
      (setWord F ++ (setWord X ++ (setWord R ++ (setWord J ++ suffix)))))
      (frameFields [guideWord g,setWord (F \ R),setWord J] (setWord X)) := by
  let fields := [List.replicate G.m true,guideWord g]
  let body := setWord F ++ (setWord X ++ (setWord R ++ (setWord J ++ suffix)))
  let w := frameFields fields body
  have hw := Machine.runs_frameField fields body 0 (by simp [fields])
  have hg := Machine.runs_frameField fields body 1 (by simp [fields])
  have hb := Machine.runs_dropFrameFields fields body 2 (by simp [fields])
  change (Machine.frameField 0).runs w (List.replicate G.m true) at hw
  change (Machine.frameField 1).runs w (guideWord g) at hg
  change (Machine.dropFrameFields 2).runs w body at hb
  have htake (M : Machine) (D : Edges G) (suffix : Word) (h : M.runs w (setWord D ++ suffix)) :
      ((Machine.frameField 0).pairOutput M |>.compose Machine.takeCountedPrefix).runs w (setWord D) :=
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hw h)
      (by simpa only [setWord,List.length_ofFn] using Machine.runs_takeCountedPrefix (setWord D) suffix)
  have hdrop (M : Machine) (D : Edges G) (suffix : Word) (h : M.runs w (setWord D ++ suffix)) :
      ((Machine.frameField 0).pairOutput M |>.compose Machine.dropCountedPrefix).runs w suffix :=
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hw h)
      (by simpa only [setWord,List.length_ofFn] using Machine.runs_dropCountedPrefix (setWord D) suffix)
  have hF := htake _ F _ hb
  have hX' := hdrop _ F _ hb
  have hX := htake _ X _ hX'
  have hR' := hdrop _ X _ hX'
  have hR := htake _ R _ hR'
  have hJ' := hdrop _ R _ hR'
  have hJ := htake _ J _ hJ'
  have hzip := Machine.runs_zipMasks (fun a b => a && !b) (setWord F) (setWord R) (by simp [setWord])
  rw [zipMasks_setWord (fun a b => a && !b) F R (F \ R) (by simp [Bool.decide_and,decide_not])] at hzip
  have hP := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hF hR) hzip
  exact Machine.runs_pairOutput _ _ w _ _ hg (Machine.runs_pairOutput _ _ w _ _ hP
    (Machine.runs_pairOutput _ _ w _ _ hJ hX))

private noncomputable def addWorkingTable : Machine :=
  let G := Machine.frameField 0
  let g := Machine.frameField 1
  let P := Machine.frameField 2
  let J := Machine.frameField 3
  let X := Machine.dropFrameFields 4
  let T := (P.pairOutput J).compose (Machine.zipMasks Bool.or)
  let rows := (G.pairOutput T).compose Machine.pieceTable
  G.pairOutput (g.pairOutput (P.pairOutput (J.pairOutput (T.pairOutput (rows.pairOutput X)))))

private theorem runs_addWorkingTable (G : Graph) (g : Guide G) (P J X : Edges G)
    (hD : ∀ v, G.degree (P ∪ J) v ≤ 2) (hne : ∀ e ∈ P ∪ J, (G.ends e).1 ≠ (G.ends e).2) :
    addWorkingTable.runs (frameFields [graphWord G,guideWord g,setWord P,setWord J] (setWord X))
      (workingInput G g P J X) := by
  let fields := [graphWord G,guideWord g,setWord P,setWord J]
  let w := frameFields fields (setWord X)
  have hG := Machine.runs_frameField fields (setWord X) 0 (by simp [fields])
  have hg := Machine.runs_frameField fields (setWord X) 1 (by simp [fields])
  have hP := Machine.runs_frameField fields (setWord X) 2 (by simp [fields])
  have hJ := Machine.runs_frameField fields (setWord X) 3 (by simp [fields])
  have hX := Machine.runs_dropFrameFields fields (setWord X) 4 (by simp [fields])
  change (Machine.frameField 0).runs w (graphWord G) at hG
  change (Machine.frameField 1).runs w (guideWord g) at hg
  change (Machine.frameField 2).runs w (setWord P) at hP
  change (Machine.frameField 3).runs w (setWord J) at hJ
  change (Machine.dropFrameFields 4).runs w (setWord X) at hX
  have hz := Machine.runs_zipMasks Bool.or (setWord P) (setWord J) (by simp [setWord])
  rw [zipMasks_setWord Bool.or P J (P ∪ J) (by simp [Bool.decide_or])] at hz
  have hT := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hP hJ) hz
  have hr := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hG hT) (Machine.runs_pieceTable G P J hD hne)
  exact Machine.runs_pairOutput _ _ w _ _ hG (Machine.runs_pairOutput _ _ w _ _ hg
    (Machine.runs_pairOutput _ _ w _ _ hP (Machine.runs_pairOutput _ _ w _ _ hJ
      (Machine.runs_pairOutput _ _ w _ _ hT (Machine.runs_pairOutput _ _ w _ _ hr hX)))))

noncomputable def Machine.prepareWorkingInput : Machine :=
  (Machine.graphPrefix.pairOutput (cutOffGuide.compose readWorkingMasks)).compose addWorkingTable

theorem Machine.runs_prepareWorkingInput (G : Graph) (g : Guide G) (F X R J : Edges G) (U : Finset (Shore G))
    (hD : ∀ v, G.degree ((F \ R) ∪ J) v ≤ 2)
    (hne : ∀ e ∈ (F \ R) ∪ J, (G.ends e).1 ≠ (G.ends e).2) :
    Machine.prepareWorkingInput.runs (pathsAndCyclesInput G g F X R J U) (workingInput G g (F \ R) J X) := by
  let suffix := setWord F ++ (setWord X ++ (setWord R ++ (setWord J ++ familyWord U)))
  let w := graphWord G ++ (guideWord g ++ suffix)
  have hm := Machine.runs_compose _ _ _ _ _ (runs_cutOffGuide G g suffix) (runs_readWorkingMasks G g F X R J (familyWord U))
  have hg := Machine.runs_graphPrefix G (guideWord g ++ suffix)
  simpa only [Machine.prepareWorkingInput,pathsAndCyclesInput,List.append_assoc,w,suffix] using
    Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hg hm) (runs_addWorkingTable G g _ _ _ hD hne)

end WeightedECSS
