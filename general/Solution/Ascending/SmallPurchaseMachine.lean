module

public import Solution.Ascending.SiteAccounts
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Mathlib.Tactic

/-! Run the sparse or mixed purchase on the encoded working quotient. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private def sparseInput : WordQuery SiteInput.word
    (fun d => graphWord d.site.scopedGraph ++ setWord d.site.fixed ++ setWord d.site.X) :=
  (siteScopedGraph.append siteFixed).append siteExternal

private def mixedInput (split : Bool) : WordQuery SiteInput.word
    (fun d => frameWord (graphWord d.site.Q) (frameWord (setWord d.site.scope)
      (frameWord (setWord (d.site.fixed \ (if split then d.site.discard else ∅))) (setWord d.site.X)))) :=
  let remove : WordQuery SiteInput.word (fun d => setWord (if split then d.site.discard else (∅ : Edges d.x.G))) :=
    match split with
    | true => siteDiscard
    | false => (siteFixed.diffMask siteFixed).castOutput (fun d => by rw [sdiff_self]; rfl)
  siteWorkingGraph.pair (siteScope.pair ((siteFixed.diffMask remove).pair siteExternal))

theorem small_site_purchase : ∃ M : Machine, ∀ (d : SiteInput), d.site.kids.card ≤ largeL →
    ∃ Y Z, M.runs d.word (frameWord (setWord Y) (setWord Z)) ∧ d.x.climb.smallRule d.i.val d.site.A d.C Y Z ∧
      ∀ u ∈ d.C, ∀ v ∈ d.C, d.x.G.joined (d.site.A ∪ Y) u v := by
  obtain ⟨S,hs⟩ := Climb.PurchaseSite.sparse_query
  obtain ⟨M,hm⟩ := Climb.PurchaseSite.mixed_query
  let noEdges := (siteFixed.diffMask siteFixed).castOutput
    (right := fun d => setWord (∅ : Edges d.x.G)) (fun d => by rw [sdiff_self]; rfl)
  let empty := noEdges.machine
  let exceptional := ((mixedInput true).machine.compose M).pairOutput empty
  let ordinary := (sparseInput.machine.compose S).pairOutput ((mixedInput false).machine.compose M)
  refine ⟨siteExceptional.machine.chooseQuery exceptional ordinary,fun d hN => ?_⟩
  let c := d.site
  have hEmpty : empty.runs d.word (setWord (∅ : Edges d.x.G)) := noEdges.runs d
  have hTest := siteExceptional.runs d
  by_cases hEx : d.site.exceptional
  · rw [decide_eq_true hEx] at hTest
    obtain ⟨Y,hY,hM,hCost,hProtect⟩ := hm c c.discard (Or.inl rfl)
    have hI := (mixedInput true).runs d
    simp only [ite_true] at hI
    have hRun : exceptional.runs d.word (frameWord (setWord Y) (setWord (∅ : Edges d.x.G))) :=
      Machine.runs_pairOutput _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hI hM) hEmpty
    have hRule := c.exceptional_rule hEx hY hCost hProtect
    exact ⟨Y,∅,Machine.runs_chooseQuery _ _ _ hTest (fun _ => hRun) (fun h => by contradiction),hRule⟩
  · rw [decide_eq_false hEx] at hTest
    obtain ⟨Y,hS,hY⟩ := hs c hEx
    obtain ⟨Z,hZ,hM,hCost,hProtect⟩ := hm c ∅ (Or.inr ⟨rfl,hEx⟩)
    have hI := (mixedInput false).runs d
    simp only [Bool.false_eq_true,ite_false] at hI
    have hRun : ordinary.runs d.word (frameWord (setWord Y) (setWord Z)) := Machine.runs_pairOutput _ _ _ _ _
      (Machine.runs_compose _ _ _ _ _ (sparseInput.runs d) hS) (Machine.runs_compose _ _ _ _ _ hI hM)
    simp only [sdiff_empty] at hCost hProtect
    have hRule := c.ordinary_rule hEx hN hY hZ hCost hProtect
    exact ⟨Y,Z,Machine.runs_chooseQuery _ _ _ hTest (fun h => by contradiction) (fun _ => hRun),hRule⟩

end WeightedECSS
