module

public import Solution.Paths.LayerVertices
public import Solution.Optimization.RationalArithmetic
import Solution.Graph.Connectivity
import Solution.Machines.BinaryFields
import Solution.Machines.BitFolds
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Solution.Machines.FrameOperations
import Solution.Machines.NaturalComparison
import Solution.Machines.WordTransforms
import Solution.Paths.TerminalLinks

/-! Evaluate the eligibility test and rational layer weight of a labelled arc. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights

private noncomputable def portFactor (out : Bool) : Machine :=
  let fields := Machine.takeFramePayload
  let state := fields.compose Machine.keepFrameContext
  let facts := fields.compose Machine.takeFramePayload
  let orientation := state.compose Machine.takeFramePayload
  let isolated := facts.compose (Machine.dropBit.compose Machine.firstBit)
  let first := facts.compose ((Machine.dropBit.compose Machine.dropBit).compose Machine.firstBit)
  let proper := Machine.combineBits (fun a b => a == (b == out)) first orientation
  let one := Machine.constantWord (ratWord 1)
  let zero := Machine.constantWord (ratWord 0)
  isolated.chooseQuery (Machine.constantWord (ratWord (1/2))) (proper.chooseQuery one zero)

private lemma runs_portFactor (G : Graph) {l : ℕ} (s : G.levelState l) (v : V G) (out : Bool) (hv : G.terminal v) :
    (portFactor out).runs (layerVertexWord G s v) (ratWord (guidePort G s v out)) := by
  let a := s (G.comp v)
  let rank := natWord (G.componentRanks (G.comp v)).val
  let state := frameWord (natWord a.1.val) [a.2]
  let terms := G.terminals (G.component G.free v)
  let first := decide (firstSelected terms v)
  let iso := decide (G.degree G.free v = 0)
  let facts := portFactsWord G v
  let input := frameWord rank (frameWord state facts)
  have hf := Machine.runs_takeFramePayload rank (frameWord state facts)
  have hs := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_keepFrameContext state facts)
  have hp := Machine.runs_compose _ _ _ _ _ hf (Machine.runs_takeFramePayload state facts)
  have ho := Machine.runs_compose _ _ _ _ _ hs (Machine.runs_takeFramePayload (natWord a.1.val) [a.2])
  have hTail := Machine.runs_dropBit (decide (G.terminal v)) [iso,first]
  have hIso := Machine.runs_compose _ _ _ _ _ hp
    (Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_firstBit iso [first]))
  have hFirst := Machine.runs_compose _ _ _ _ _ hp
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hTail (Machine.runs_dropBit iso [first]))
      (Machine.runs_firstBit first []))
  have hTest := Machine.runs_combineBits (fun a b => a == (b == out)) _ _ hFirst ho
  have hv' : v ∈ terms := mem_filter.mpr ⟨(Graph.mem_component_iff G _ _ _).mpr (Graph.joined_refl G _ _),hv⟩
  have hFirstEq : first = decide (∀ u ∈ terms, v ≤ u) := by
    apply decide_eq_decide.mpr
    refine ⟨fun h u hu => le_of_not_gt (fun hn => h.2 ⟨u,hu,hn⟩),fun h => ⟨hv',?_⟩⟩
    rintro ⟨u,hu,hn⟩
    exact (not_lt_of_ge (h u hu)) hn
  rw [hFirstEq] at hTest
  have hChoice := Machine.runs_chooseQuery _ (Machine.constantWord (ratWord 1)) (Machine.constantWord (ratWord 0))
    (out := ratWord (if decide (∀ u ∈ terms, v ≤ u) == (a.2 == out) then 1 else 0)) hTest
    (fun h => by rw [h]; exact Machine.runs_constantWord input (ratWord 1))
    (fun h => by rw [h]; exact Machine.runs_constantWord input (ratWord 0))
  have h := Machine.runs_chooseQuery _ _ _ (w := input) (out := ratWord (guidePort G s v out)) hIso
    (fun h => by
      have h0 : G.degree G.free v = 0 := of_decide_eq_true h
      simpa only [guidePort,ite_eq_left h0] using Machine.runs_constantWord input (ratWord (1/2)))
    (fun h => by
      have h0 : G.degree G.free v ≠ 0 := of_decide_eq_false h
      simpa only [guidePort,ite_eq_right h0,a,terms] using hChoice)
  exact h

private noncomputable def vertexTerminal : Machine :=
  (Machine.takeFramePayload.compose Machine.takeFramePayload).compose Machine.firstBit

private lemma runs_vertexTerminal (G : Graph) {l : ℕ} (s : G.levelState l) (v : V G) :
    vertexTerminal.runs (layerVertexWord G s v) [decide (G.terminal v)] := by
  let a := s (G.comp v)
  let state := frameWord (natWord a.1.val) [a.2]
  let facts := portFactsWord G v
  have h := Machine.runs_compose _ _ _ _ _ (Machine.runs_takeFramePayload (natWord (G.componentRanks (G.comp v)).val)
    (frameWord state facts)) (Machine.runs_takeFramePayload state facts)
  exact Machine.runs_compose _ _ _ _ _ h (Machine.runs_firstBit _ _)

private lemma layerArc_eligible (G : Graph) (a : Arc G) :
    a.1 ∈ G.terminalLinks ↔ G.terminal (G.arcEnds a).1 ∧ G.terminal (G.arcEnds a).2 ∧
      G.comp (G.arcEnds a).1 ≠ G.comp (G.arcEnds a).2 := by
  rcases a with ⟨e,b⟩
  have hComp : G.comp (G.ends e).1 = G.comp (G.ends e).2 ↔
      G.joined G.free (G.ends e).1 (G.ends e).2 := by
    rw [← Graph.component_eq_iff]
    exact Subtype.ext_iff
  have hExterior : e ∈ G.lo ↔ G.comp (G.ends e).1 ≠ G.comp (G.ends e).2 := by
    unfold Graph.lo Graph.exterior
    rw [mem_filter,← hComp]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    rw [Graph.links,mem_sdiff]
    exact ⟨mem_univ _,fun hf => h (hComp.mpr (Graph.joined_of_mem G hf))⟩
  rw [terminalLinks_spec,hExterior]
  cases b
  · simp only [Graph.arcEnds,Bool.false_eq_true,ite_false]
    tauto
  · simp only [Graph.arcEnds,ite_true,Prod.fst_swap,Prod.snd_swap,ne_comm]
    tauto

private noncomputable def advanceLayer (l : ℕ) : Machine :=
  Machine.finiteDispatch Machine.identityWord (fun i : Fin l => Machine.constantWord (natWord ((i.val+1)%l)))

private lemma runs_advanceLayer {l : ℕ} (i : Fin l) :
    (advanceLayer l).runs (natWord i.val) (natWord ((i.val+1)%l)) :=
  Machine.runs_finiteDispatch _ _ i (Machine.runs_identityWord _) (Machine.runs_constantWord _ _)

noncomputable def Machine.layerArcWeight (l : ℕ) : Machine :=
  let vertices := Machine.keepFrameContext
  let tail := vertices.compose Machine.keepFrameContext
  let head := vertices.compose Machine.takeFramePayload
  let guide := Machine.takeFramePayload
  let left := tail.compose Machine.keepFrameContext
  let right := head.compose Machine.keepFrameContext
  let exterior := ((left.pairOutput right).compose Machine.equalNat).negateBit
  let terminal := (tail.compose vertexTerminal).andQuery (head.compose vertexTerminal)
  let level := (Machine.takeFramePayload.compose Machine.keepFrameContext).compose Machine.keepFrameContext
  let consecutive := (((tail.compose level).compose (advanceLayer l)).pairOutput (head.compose level)).compose Machine.equalNat
  let eligible := terminal.andQuery (exterior.andQuery consecutive)
  let factor := Machine.constantWord (ratWord (2*(l:ℚ)))
  let start := (factor.pairOutput guide).compose Machine.multiplyRat
  let first := (start.pairOutput (tail.compose (portFactor true))).compose Machine.multiplyRat
  let full := (first.pairOutput (head.compose (portFactor false))).compose Machine.multiplyRat
  eligible.chooseQuery full (Machine.constantWord (ratWord 0))

set_option maxHeartbeats 600000 in
theorem Machine.runs_layerArcWeight (G : Graph) {l : ℕ} (s : G.levelState l) (g : Guide G) (a : Arc G) :
    (Machine.layerArcWeight l).runs (frameWord (frameWord (layerVertexWord G s (G.arcEnds a).1)
      (layerVertexWord G s (G.arcEnds a).2)) (ratWord (g a.1))) (ratWord (guideArcWeight G s g a)) := by
  let v := (G.arcEnds a).1
  let w := (G.arcEnds a).2
  let leftWord := layerVertexWord G s v
  let rightWord := layerVertexWord G s w
  let q := ratWord (g a.1)
  let input := frameWord (frameWord leftWord rightWord) q
  have hVerts := Machine.runs_keepFrameContext (frameWord leftWord rightWord) q
  have hGuide := Machine.runs_takeFramePayload (frameWord leftWord rightWord) q
  have hV := Machine.runs_compose _ _ _ _ _ hVerts (Machine.runs_keepFrameContext leftWord rightWord)
  have hW := Machine.runs_compose _ _ _ _ _ hVerts (Machine.runs_takeFramePayload leftWord rightWord)
  have hRank (u : V G) : Machine.keepFrameContext.runs (layerVertexWord G s u) (natWord (G.componentRanks (G.comp u)).val) :=
    Machine.runs_keepFrameContext _ _
  have hL := Machine.runs_compose _ _ _ _ _ hV (hRank v)
  have hR := Machine.runs_compose _ _ _ _ _ hW (hRank w)
  have hSame := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hL hR)
    (Machine.runs_equalNat (G.componentRanks (G.comp v)).val (G.componentRanks (G.comp w)).val)
  have hEq : ((G.componentRanks (G.comp v)).val = (G.componentRanks (G.comp w)).val) ↔ G.comp v = G.comp w := by
    rw [Fin.val_inj,G.componentRanks.injective.eq_iff]
  rw [decide_eq_decide.mpr hEq] at hSame
  have hE := Machine.runs_negateBit _ hSame
  have hVT := Machine.runs_compose _ _ _ _ _ hV (runs_vertexTerminal G s v)
  have hWT := Machine.runs_compose _ _ _ _ _ hW (runs_vertexTerminal G s w)
  have hTerminal := Machine.runs_andQuery _ _ hVT hWT
  let level := (Machine.takeFramePayload.compose Machine.keepFrameContext).compose Machine.keepFrameContext
  have hLevel (u : V G) : level.runs (layerVertexWord G s u) (natWord (s (G.comp u)).1.val) := by
    let a' := s (G.comp u)
    let state := frameWord (natWord a'.1.val) [a'.2]
    have hRest := Machine.runs_takeFramePayload (natWord (G.componentRanks (G.comp u)).val)
      (frameWord state (portFactsWord G u))
    exact Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hRest
      (Machine.runs_keepFrameContext state (portFactsWord G u)))
      (Machine.runs_keepFrameContext (natWord a'.1.val) [a'.2])
  have hCur := Machine.runs_compose _ _ _ _ _ (Machine.runs_compose _ _ _ _ _ hV (hLevel v))
    (runs_advanceLayer (s (G.comp v)).1)
  have hNext := Machine.runs_compose _ _ _ _ _ hW (hLevel w)
  have hCon := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hCur hNext)
    (Machine.runs_equalNat (((s (G.comp v)).1.val+1)%l) (s (G.comp w)).1.val)
  let good := a.1 ∈ G.terminalLinks ∧ (s (G.comp w)).1.val = ((s (G.comp v)).1.val+1)%l
  have hTest := Machine.runs_andQuery _ _ hTerminal (Machine.runs_andQuery _ _ hE hCon)
  have hForm : ((decide (G.terminal v) && decide (G.terminal w)) &&
      (!decide (G.comp v = G.comp w) && decide (((s (G.comp v)).1.val+1)%l = (s (G.comp w)).1.val))) = decide good := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,good,layerArc_eligible]
    by_cases h : G.comp v = G.comp w <;> simp [h,eq_comm,v,w]
  rw [hForm] at hTest
  refine Machine.runs_chooseQuery _ _ _ (w := input) (out := ratWord (guideArcWeight G s g a)) hTest (fun h => ?_) (fun h => ?_)
  · have hg : good := of_decide_eq_true h
    have he := (layerArc_eligible G a).mp hg.1
    have hF := Machine.runs_constantWord input (ratWord (2*(l:ℚ)))
    have hStart := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hF hGuide)
      (Machine.runs_multiplyRat (2*(l:ℚ)) (g a.1))
    have hPortV := Machine.runs_compose _ _ _ _ _ hV (runs_portFactor G s v true he.1)
    have hPortW := Machine.runs_compose _ _ _ _ _ hW (runs_portFactor G s w false he.2.1)
    have hFirst := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hStart hPortV)
      (Machine.runs_multiplyRat (2*(l:ℚ)*g a.1) (guidePort G s v true))
    have hFull := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ input _ _ hFirst hPortW)
      (Machine.runs_multiplyRat (2*(l:ℚ)*g a.1*guidePort G s v true) (guidePort G s w false))
    have hValue : guideArcWeight G s g a = 2*l*g a.1*guidePort G s v true*guidePort G s w false := ite_eq_left hg
    exact hValue.symm ▸ hFull
  · have hg : ¬ good := of_decide_eq_false h
    have hValue : guideArcWeight G s g a = 0 := ite_eq_right hg
    exact hValue.symm ▸ Machine.runs_constantWord input (ratWord 0)

end BoundedWeights
