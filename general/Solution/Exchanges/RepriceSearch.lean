module

public import Solution.Exchanges.PackingSearch
public import Solution.Exchanges.RepriceTreeTest
public import Solution.Exchanges.TerminalPacking
import Solution.Machines.BitFolds
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.UnaryArithmetic
import Solution.Machines.WordTransforms
import Mathlib.Tactic

/-! Obtain the dominated support, descend in the potential, and test the terminal packing. -/

public section
noncomputable section
set_option autoImplicit false

namespace WeightedECSS

private def supportedSearch (h : ℚ) : Machine :=
  let width := PackingInput.width.machine.compose (Machine.unaryLengthAffine 2 0)
  let support := PackingInput.prefixQuery.machine.compose Machine.arcPacking
  let table := (width.pairOutput support).compose Machine.framePackingList
  let pack := (Machine.identityWord.pairOutput table).compose (Machine.searchPacking h)
  let terminal := PackingInput.prefixQuery.machine.concatOutput pack
  terminal.pairOutput table

private theorem runs_supportedSearch (a : PackingInput) (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (hctx : a.G.context (realPoint a.g)) (hD : a.G.packing a.r a.D)
    (hmin : ∀ Y, a.G.packing a.r Y → a.G.arcPrice a.D ≤ a.G.arcPrice Y) :
    ∃ (Y : Arcs a.G) (w : Mix (Arcs a.G)), a.G.dominated (realPoint a.g) a.r w ∧ a.G.packing a.r Y ∧
      a.G.potential h Y ≤ (2+(nu h : ℝ))*a.G.z (realPoint a.g) ∧ a.G.moveStable h (realPoint a.g) a.r w Y ∧
      (supportedSearch h).runs a.word (frameWord ((⟨a.G,a.g,a.r,Y⟩ : PackingInput).word) (wordBatch (w.map (moveItem a.G)))) := by
  obtain ⟨w,hW,hDom,_⟩ := Machine.runs_arcPacking a.G a.g a.r hctx.2.2.2.1
  have hP := a.G.initial_potential_le hh.le hD hDom hmin
  have hWidth := Machine.runs_unaryLengthAffine 2 0 (List.replicate a.G.m true)
  simp only [List.length_replicate,Nat.mul_two,Nat.add_zero] at hWidth
  have hCount := Machine.runs_compose _ _ _ _ _ (PackingInput.width.runs a) hWidth
  have hSupport := Machine.runs_compose _ _ _ _ _ (PackingInput.prefixQuery.runs a) hW
  have hTable := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _ hCount hSupport)
    (Machine.runs_framePackingList a.G w)
  obtain ⟨Y,hYrun,hY,hDec,hStop⟩ := Machine.runs_searchPacking a hh hh' w hctx hD hDom hP
  have hs := Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ a.word _ _
    (Machine.runs_identityWord a.word) hTable) hYrun
  have hTerminal := Machine.runs_concatOutput _ _ a.word _ _ (PackingInput.prefixQuery.runs a) hs
  rw [show a.prefix ++ a.G.arcsWord Y = (⟨a.G,a.g,a.r,Y⟩ : PackingInput).word by
    simp only [PackingInput.prefix,PackingInput.word,PackingInput.tail,List.append_assoc]] at hTerminal
  exact ⟨Y,w,hDom,hY,hDec.trans hP,hStop,Machine.runs_pairOutput _ _ a.word _ _ hTerminal hTable⟩

private def anyOutput : Machine := (Machine.mapWord (fun _ => [true]) []).compose Machine.anyBit

private theorem runs_anyOutput (w : Word) : anyOutput.runs w [decide (w ≠ [])] := by
  have hw := Machine.runs_mapWord (fun _ => [true]) [] w
  simp only [← List.map_eq_flatMap,List.append_nil] at hw
  have h := Machine.runs_anyBit (w.map (fun _ => true))
  have he : (w.map fun _ => true).any id = decide (w ≠ []) := by cases w <;> simp
  rw [he] at h
  exact Machine.runs_compose _ _ _ _ _ hw h

private def testTerminal (h : ℚ) : Machine :=
  let report := Machine.keepFrameContext.compose (Machine.terminalPacking h)
  (report.compose anyOutput).chooseQuery (report.compose Machine.repriceTag) (Machine.repriceAfterSearch h)

set_option maxHeartbeats 650000 in
private theorem runs_testTerminal (a : PackingInput) (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (w : Mix (Arcs a.G)) (hctx : a.G.context (realPoint a.g)) (hD : a.G.packing a.r a.D)
    (hw : a.G.dominated (realPoint a.g) a.r w) (hpot : a.G.potential h a.D ≤ (2+(nu h : ℝ))*a.G.z (realPoint a.g))
    (hmin : ∀ Y, a.G.packing a.r Y → (2-(epsilon h : ℝ))*a.G.z (realPoint a.g) < a.G.arcPrice Y)
    (hStop : a.G.moveStable h (realPoint a.g) a.r w a.D) :
    RepriceAnswer (testTerminal h) h a.G a.g (frameWord a.word (wordBatch (w.map (moveItem a.G)))) := by
  let G := a.G
  let input := frameWord a.word (wordBatch (w.map (moveItem G)))
  let report := Machine.keepFrameContext.compose (Machine.terminalPacking h)
  have read := Machine.runs_keepFrameContext a.word (wordBatch (w.map (moveItem G)))
  have ht := Machine.runs_terminalPacking h hh hh' a.G a.g a.r a.D hctx hD hpot
  have he : graphWord G ++ guideWord a.g ++ natWord a.r.val ++ G.arcsWord a.D = a.word := by
    simp only [PackingInput.word,PackingInput.tail,List.append_assoc,G]
  rw [he] at ht
  have hResult (v : Word) (h0 : (Machine.terminalPacking h).runs a.word v) :
      report.runs input v := Machine.runs_compose _ _ _ _ _ read h0
  have hFinish (v v' : Word) (hn : v ≠ []) (hM : (Machine.terminalPacking h).runs a.word v)
      (hTag : Machine.repriceTag.runs v v') : (testTerminal h).runs input v' := by
    have hr := hResult v hM
    have hTest := Machine.runs_compose _ _ _ _ _ hr (runs_anyOutput v)
    rw [decide_eq_true hn] at hTest
    exact Machine.runs_chooseQuery _ _ _ hTest (fun _ => Machine.runs_compose _ _ _ _ _ hr hTag) (by simp)
  rcases ht with ⟨hr,hBounds⟩ | ⟨H,hM,hF,hC⟩ | ⟨v,hM,hv⟩
  · have hs : G.atStop h (realPoint a.g) a.r w a.D :=
      ⟨hh,hh',hctx,hw,hD,hmin,hStop,hBounds⟩
    have hAnswer := Machine.runs_repriceAfterSearch a h w hs
    have hTest := Machine.runs_compose _ _ _ _ _ (hResult [] hr) (runs_anyOutput [])
    exact RepriceAnswer.transport (fun _ h => Machine.runs_chooseQuery _ _ _ hTest (by simp) (fun _ => h)) hAnswer
  · exact Or.inl ⟨H,hFinish _ _ (by simp) hM (Machine.runs_repriceTag_false _),hF,hC⟩
  · exact Or.inr (Or.inl ⟨v,hFinish _ _ (by simp) hM (Machine.runs_repriceTag_true _),hv⟩)

def Machine.repriceSearch (h : ℚ) : Machine := (supportedSearch h).compose (testTerminal h)

theorem Machine.runs_repriceSearch (a : PackingInput) (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (hctx : a.G.context (realPoint a.g)) (hD : a.G.packing a.r a.D)
    (hmin : ∀ Y, a.G.packing a.r Y → a.G.arcPrice a.D ≤ a.G.arcPrice Y)
    (hbuy : (2-(epsilon h : ℝ))*a.G.z (realPoint a.g) < a.G.arcPrice a.D) :
    RepriceAnswer (Machine.repriceSearch h) h a.G a.g a.word := by
  obtain ⟨Y,w,hw,hY,hP,hStop,hSearch⟩ := runs_supportedSearch a h hh hh' hctx hD hmin
  exact RepriceAnswer.transport (fun _ h => Machine.runs_compose _ _ _ _ _ hSearch h)
    (runs_testTerminal ⟨a.G,a.g,a.r,Y⟩ h hh hh' w hctx hY hw hP (fun B hB => hbuy.trans_le (hmin B hB)) hStop)

end WeightedECSS
