module

public import Solution.Ascending.GridWire
import Solution.Machines.GraphRows
import Solution.Machines.UnaryLookups
import Solution.Machines.UnaryArithmetic
import Solution.Machines.TrimSuffix
import Solution.Machines.FrameOperations
import Solution.Machines.Composition
import Mathlib.Tactic

/-! Read the guide vectors and grid data needed to select a reset residue. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace WeightedECSS
open Graph

private noncomputable def dropGuidePair : Machine :=
  (Machine.keepFrameContext.pairOutput Machine.dropRatWords).compose Machine.dropRatWords

theorem guideWord_flatMap {G : Graph} (d : Guide G) : guideWord d = (List.ofFn d).flatMap ratWord := by
  simp [guideWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

private theorem runs_dropGuidePair {G : Graph} (g d : Guide G) (tail : Word) :
    dropGuidePair.runs (frameWord (List.replicate G.m true) (guideWord g ++ guideWord d ++ tail)) tail := by
  let width := List.replicate G.m true
  let w := guideWord g ++ guideWord d ++ tail
  have hg := Machine.runs_dropRatWords (List.ofFn g) (guideWord d ++ tail) G.m (by simp)
  have hd := Machine.runs_dropRatWords (List.ofFn d) tail G.m (by simp)
  rw [show (List.ofFn g).drop G.m = [] by simp,List.flatMap_nil,List.nil_append] at hg
  rw [show (List.ofFn d).drop G.m = [] by simp,List.flatMap_nil,List.nil_append] at hd
  have hg' : Machine.dropRatWords.runs (frameWord width w) (guideWord d ++ tail) := by
    dsimp only [w]
    rw [guideWord_flatMap g,List.append_assoc]
    simpa only [width,List.length_ofFn] using hg
  have hd' : Machine.dropRatWords.runs (frameWord width (guideWord d ++ tail)) tail := by
    rw [guideWord_flatMap]
    simpa only [width,List.length_ofFn] using hd
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ _ _ _
    (Machine.runs_keepFrameContext width w) hg') hd'

private noncomputable def resetInputGrid : Machine :=
  (Machine.edgeCount.pairOutput Machine.dropGraph).compose dropGuidePair

private noncomputable def resetInputGuides : Machine :=
  let fields := Machine.edgeCount.pairOutput Machine.dropGraph
  fields.compose ((dropGuidePair.pairOutput Machine.takeFramePayload).compose Machine.trimSuffix)

private noncomputable def readPaddedResetInput (k : ℕ) : Machine :=
  let padded := resetInputGrid.concatOutput (Machine.unaryLengthAffine k k)
  Machine.edgeCount.pairOutput ((padded.compose Machine.readGrid).pairOutput resetInputGuides)

private theorem runs_readPaddedResetInput (G : Graph) (g d : Guide G) (p : Grid) (k : ℕ)
    (hfirst : p.first.natAbs ≤ k*(graphWord G).length+k)
    (hcount' : p.count ≤ k*(graphWord G).length+k) :
    (readPaddedResetInput k).runs (graphWord G ++ guideWord g ++ guideWord d ++ p.word)
      (frameWord (List.replicate G.m true) (frameWord
        (frameWord (List.replicate p.count true) (ratWord (p.top 0))) (guideWord g ++ guideWord d))) := by
  let tail := guideWord g ++ guideWord d ++ p.word
  let input := graphWord G ++ tail
  let width := List.replicate G.m true
  let pad := List.replicate (k*input.length+k) true
  have hcount := Machine.runs_edgeCount G tail
  have hdrop := Machine.runs_dropGraph G tail
  have hpair := Machine.runs_pairOutput _ _ input _ _ hcount hdrop
  have hg := runs_dropGuidePair g d p.word
  have hgrid := Machine.runs_compose _ _ input _ _ hpair hg
  have hguides := Machine.runs_compose _ _ input _ _ hpair (Machine.runs_compose _ _ _ _ _
    (Machine.runs_pairOutput _ _ _ _ _ hg (Machine.runs_takeFramePayload width tail))
    (Machine.runs_trimSuffix p.word (guideWord g ++ guideWord d) p.word rfl))
  have hpad : (Machine.unaryLengthAffine k k).runs input pad := by
    simpa only [pad,mul_comm input.length k] using Machine.runs_unaryLengthAffine k k input
  have hL : (graphWord G).length ≤ input.length := by simp [input]
  have hwidth : pad.length = k*input.length+k := List.length_replicate
  have hx : k*(graphWord G).length+k ≤ pad.length := by
    rw [hwidth]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k hL) k
  have hpadded : (resetInputGrid.concatOutput (Machine.unaryLengthAffine k k)).runs
      input (p.word ++ pad) := Machine.runs_concatOutput _ _ input _ _ hgrid hpad
  have hread := Machine.runs_compose _ _ input _ _ hpadded (Machine.runs_readGrid p pad
    (hfirst.trans hx) (hcount'.trans hx))
  simpa only [readPaddedResetInput,resetInputGuides,input,tail,List.append_assoc] using
    Machine.runs_pairOutput _ _ input _ _ hcount (Machine.runs_pairOutput _ _ input _ _ hread hguides)

/-- The first field is the unary label count, followed by the framed grid
data and the two unframed guide vectors. -/
noncomputable def Machine.readResetInput : Machine := readPaddedResetInput (10^41)

theorem Machine.runs_readResetInput (G : Graph) (g d : Guide G) (p : Grid)
    (hd : G.admissible d) (hp : G.grid d p) :
    Machine.readResetInput.runs (graphWord G ++ guideWord g ++ guideWord d ++ p.word)
      (frameWord (List.replicate G.m true) (frameWord
        (frameWord (List.replicate p.count true) (ratWord (p.top 0))) (guideWord g ++ guideWord d))) := by
  apply runs_readPaddedResetInput
  · apply (G.grid_first_le_length hd hp.1).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)
  · apply (G.grid_count_le_length hd hp).trans
    calc
      _ = ((10^40 : ℕ)*2)*(graphWord G).length + (1+10^40) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (by norm_num)) (by norm_num)

end WeightedECSS
