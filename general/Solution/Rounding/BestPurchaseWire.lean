module

public import Solution.Rounding.GuideSearchOracle
import Solution.Machines.GraphValues
import Solution.Optimization.RationalQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Keep the cheaper feasible purchase in one edge-mask field. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Rounding
open Graph

structure PickPurchase where
  G : Graph
  best : Edges G
  next : Option (Edges G)

namespace PickPurchase

@[expose] def word (a : PickPurchase) : Word :=
  frameWord (graphWord a.G) (frameWord (setWord a.best) (buyWord a.next))

@[expose] def selected (a : PickPurchase) : Edges a.G :=
  a.next.elim a.best (fun H => if a.G.price H < a.G.price a.best then H else a.best)

private structure Valid where
  G : Graph
  best : Edges G
  next : Edges G

private def Valid.word (a : Valid) : Word := (⟨a.G,a.best,some a.next⟩ : PickPurchase).word

private def decidePurchase : WordQuery Valid.word (fun a =>
    setWord (if a.G.price a.next < a.G.price a.best then a.next else a.best)) :=
  let raw := WordQuery.id Valid.word
  let price := raw.left.mapOutput Machine.graphPriceVector (fun a => by simpa using Machine.runs_graphPriceVector a.G [])
  let new : WordQuery Valid.word (fun a => setWord a.next) :=
    raw.right.right.mapOutput Machine.dropBit (fun a => Machine.runs_dropBit true (setWord a.next))
  let old := raw.right.left
  let test : WordQuery Valid.word (fun a => [decide (a.G.price a.next < a.G.price a.best)]) :=
    (new.sumOn price).lessRat (old.sumOn price)
  (test.choose new old).castOutput
    (fun a => by by_cases h : a.G.price a.next < a.G.price a.best <;> simp [h])

def query : WordQuery word (fun a => setWord a.selected) := by
  let raw := WordQuery.id word
  let tag := raw.right.right.machine.compose Machine.firstBit
  refine ⟨tag.chooseQuery decidePurchase.machine raw.right.left.machine,fun a => ?_⟩
  cases h : a.next with
  | none =>
    have hRead : raw.right.right.machine.runs a.word [false] := by
      simpa only [h,buyWord,Option.elim_none] using raw.right.right.runs a
    have hTag := Machine.runs_compose _ _ _ _ _ hRead (Machine.runs_firstBit false [])
    exact Machine.runs_chooseQuery _ _ _ hTag (by simp) (fun _ => by
      simpa only [selected,h,Option.elim_none] using raw.right.left.runs a)
  | some H =>
    have hRead : raw.right.right.machine.runs a.word (true :: setWord H) := by
      simpa only [h,buyWord,Option.elim_some] using raw.right.right.runs a
    have hTag := Machine.runs_compose _ _ _ _ _ hRead (Machine.runs_firstBit true (setWord H))
    have hr := decidePurchase.runs ⟨a.G,a.best,H⟩
    have hw : (⟨a.G,a.best,H⟩ : Valid).word = a.word := by simp only [Valid.word,word,h]
    exact Machine.runs_chooseQuery _ _ _ hTag (fun _ => by
      simpa only [hw,selected,h,Option.elim_some] using hr) (by simp)

end PickPurchase
end WeightedECSS.Rounding
