module

public import Solution.Exchanges.MoveWeights
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FiniteLookup
import Mathlib.Tactic

/-! Decompose a packing change into a polynomial list of adjacent moves. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def positiveSize : WordQuery MoveInput.framed (fun s => [decide (0 < s.G.moveSize s.D s.Y)]) :=
  WordQuery.compareNat (WordQuery.const MoveInput.framed (natWord 0)) MoveInput.sizeQuery

private def scaleContext : WordQuery MoveInput.framed
    (fun s => frameWord (s.G.arcsWord s.D) (ratWord (s.G.moveSize s.D s.Y : ℚ))) :=
  MoveInput.baseQuery.pair MoveInput.sizeQuery.ratNaturals

private def adjacentFromFrame : Machine :=
  let decompose := (scaleContext.machine.pairOutput Machine.rawMoves).compose Machine.scaleMoves
  positiveSize.machine.chooseQuery decompose (Machine.constantWord (natWord 0))

def Machine.adjacentMoves : Machine := MoveInput.read.machine.compose adjacentFromFrame

theorem Machine.runs_adjacentMoves (s : MoveInput) (hD : s.G.packing s.r s.D) (hY : s.G.packing s.r s.Y) :
    ∃ l : Mix (Arcs s.G), Machine.adjacentMoves.runs s.word (mixWord s.G.arcsWord l) ∧ s.G.moveList s.r s.D s.Y l := by
  by_cases hn : 0 < s.G.moveSize s.D s.Y
  · obtain ⟨xs,h,hRaw⟩ := Machine.runs_rawMoves ⟨s,hn⟩ hD hY
    have hSize (a : Arcs s.G × ℚ) (ha : a ∈ xs) : 0 < s.G.moveSize s.D a.1 := by
      have hN := (h.1 a ha).2
      exact s.G.moveSize_pos hD hN.2.1 (Ne.symm hN.2.2.1)
    have hScaled := Machine.runs_compose _ _ _ _ _
      (Machine.runs_pairOutput _ _ s.framed _ _ (scaleContext.runs s) hRaw)
      (Machine.runs_scaleMoves s.G s.D s.Y xs hSize)
    have hOut : adjacentFromFrame.runs s.framed (mixWord s.G.arcsWord (scaledMoves s.G s.D s.Y xs)) :=
      Machine.runs_chooseQuery _ _ _ (positiveSize.runs s) (fun _ => hScaled)
        (fun h => (of_decide_eq_false h hn).elim)
    exact ⟨_,Machine.runs_compose _ _ _ _ _ (MoveInput.read.runs s) hOut,
      scaledMoves_valid s.G s.r s.D s.Y hn xs h⟩
  · have he : s.Y = s.D := by
      by_contra h
      exact hn (s.G.moveSize_pos hD hY h)
    have hOut : adjacentFromFrame.runs s.framed (natWord 0) :=
      Machine.runs_chooseQuery _ _ _ (positiveSize.runs s)
        (fun h => (hn (of_decide_eq_true h)).elim) (fun _ => Machine.runs_constantWord _ _)
    exact ⟨[],Machine.runs_compose _ _ _ _ _ (MoveInput.read.runs s) hOut,by simp [Graph.moveList,mean,he]⟩

theorem adjacent_moves :
    ∃ M : Machine, ∀ (G : Graph) (r : V G) (D Y : Arcs G), G.packing r D → G.packing r Y →
      ∃ l : Mix (Arcs G),
        M.runs (graphWord G ++ natWord r.val ++ G.arcsWord D ++ G.arcsWord Y) (mixWord G.arcsWord l) ∧
        (∀ b ∈ l, G.neighbor r D b.1 ∧ 0 ≤ b.2) ∧
        (∀ e, G.arcIndicator Y e - G.arcIndicator D e =
          mean l (fun N => G.arcIndicator N e - G.arcIndicator D e)) ∧
        (l.map Prod.snd).sum ≤ ((Y \ D).card : ℚ) ∧ (Y \ D).card ≤ 2*(G.n-1) := by
  refine ⟨Machine.adjacentMoves,?_⟩
  intro G r D Y hD hY
  obtain ⟨l,hRun,h⟩ := Machine.runs_adjacentMoves ⟨G,r,D,Y⟩ hD hY
  exact ⟨l,hRun,h.1,h.2.1,h.2.2,G.moveSize_le hY⟩

end WeightedECSS
