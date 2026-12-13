module

public import Solution.Exchanges.MoveTick
public import Solution.Exchanges.MovePrecision
public import Solution.Machines.WordFolds
import all Solution.Flow.FlowEncodingBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The peel runs at most one more step than the number of oriented labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Flow

@[expose] def moveTraceBound (G : Graph) (r : V G) (p : Fin (G.m+G.m) → ℚ) : ℕ :=
  ((G.packingNetwork r).capacityWord p).length + (3*(G.m+G.m+3))*(G.m+G.m+1)

@[expose] def moveTracePad (G : Graph) (r : V G) (p : Fin (G.m+G.m) → ℚ) : Word :=
  List.replicate ((2*(G.m+G.m)+10)*(4*moveTraceBound G r p+20)) true

private theorem capacity_width (G : Graph) (r : V G) (p : Fin (G.m+G.m) → ℚ) (k : ℕ)
    (h : ∀ a, (ratWord (p a)).length ≤ k) : ((G.packingNetwork r).capacityWord p).length ≤ (G.m+G.m)*k := by
  change ((List.ofFn p).flatMap ratWord).length ≤ _
  rw [List.length_flatMap,List.map_ofFn,List.sum_ofFn]
  calc
    ∑ e, (ratWord (p e)).length ≤ ∑ _e : Fin (G.m+G.m), k := sum_le_sum fun e _ => h e
    _ = _ := by simp

private theorem moveState_width (G : Graph) (r : V G) (D : Arcs G) (original : Fin (G.m+G.m) → ℚ)
    (p q : Fin (G.m+G.m) → ℚ) (w u a : ℚ) (Y : Arcs G) (done : Mix (Arcs G))
    (hW : (ratWord u).length ≤ 4*moveTraceBound G r original+7)
    (hP : ∀ e, (ratWord (q e)).length ≤ 4*moveTraceBound G r original+7)
    (hA : (ratWord a).length ≤ 4*moveTraceBound G r original+7) :
    (moveState G r q u (done ++ [(Y,a)])).length ≤
      (moveState G r p w done).length + (moveJob G r D (moveTracePad G r original)).length := by
  let k := 4*moveTraceBound G r original+7
  have hp := capacity_width G r q k hP
  have hPad : (moveTracePad G r original).length ≤ (moveJob G r D (moveTracePad G r original)).length := by
    change _ ≤ (frameWord (graphWord G) (frameWord (natWord r.val) (frameWord (G.arcsWord D)
      (frameWord (G.packingNetwork r).word (moveTracePad G r original))))).length
    simp only [frameWord_length]
    omega
  simp only [moveState,List.map_append,List.map_cons,List.map_nil,wordBatch,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.length_append,frameWord_length,batch_entry_word_length,moveItem,
    arcsWord_ofFn,List.length_ofFn] at *
  have hPad' : (2*(G.m+G.m)+10)*(4*moveTraceBound G r original+20) ≤
      (moveJob G r D (moveTracePad G r original)).length := by simpa only [moveTracePad,List.length_replicate] using hPad
  dsimp only [k] at hp
  nlinarith only [hp,hW,hA,hPad']

@[expose] def validMoveTrace (G : Graph) (r : V G) (D : Arcs G) (xs : Mix (Arcs G))
    (w : ℚ) (p : Fin (G.m+G.m) → ℚ) : Prop :=
  (∀ a ∈ xs, 0 < a.2 ∧ G.neighbor r D a.1) ∧ (xs.map Prod.snd).sum = w ∧
    ∀ e, (xs.map fun a => a.2 * G.moveCandidate D a.1 e).sum = p e

private theorem trace_idle (G : Graph) (r : V G) (D : Arcs G) (original : Fin (G.m+G.m) → ℚ)
    (done : Mix (Arcs G)) (j : ℕ) :
    InputBoundedWordFold Machine.moveTick (moveState G r (fun _ => 0) 0 done)
      (List.replicate j (moveJob G r D (moveTracePad G r original))) (moveState G r (fun _ => 0) 0 done) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    rw [List.replicate_succ]
    exact .cons (Machine.runs_moveTick_zero G r D _ done _) (Nat.le_add_right _ _) ih

private theorem trace_zero (G : Graph) (r : V G) (D : Arcs G) (original : Fin (G.m+G.m) → ℚ)
    (j : ℕ) (p : Fin (G.m+G.m) → ℚ) (w : ℚ) (hp : G.moveScaled r D w p)
    (done : Mix (Arcs G)) (hz : w = 0) :
    ∃ xs : Mix (Arcs G), validMoveTrace G r D xs w p ∧
      InputBoundedWordFold Machine.moveTick (moveState G r p w done)
        (List.replicate j (moveJob G r D (moveTracePad G r original))) (moveState G r (fun _ => 0) 0 (done ++ xs)) := by
  have hP0 : p = fun _ => 0 := by
    funext e
    obtain ⟨h0,h1⟩ := RootedCuts.scaledFeasible_box hp.1 e
    exact le_antisymm (hz ▸ h1) h0
  exact ⟨[],by simp [validMoveTrace,hz,hP0],by simpa only [hz,hP0,List.append_nil] using trace_idle G r D original done j⟩

set_option maxHeartbeats 650000 in
private theorem move_trace (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D)
    (original : Fin (G.m+G.m) → ℚ) (j k : ℕ) (hj : k+j ≤ G.m+G.m+1) (Q : ℕ) (hQ : 0 < Q)
    (hScale : Q ≤ 2^(((G.packingNetwork r).capacityWord original).length + (3*(G.m+G.m+3))*k))
    (p : Fin (G.m+G.m) → ℚ) (w : ℚ) (hw : w ≤ 1) (hp : G.moveScaled r D w p)
    (hwi : integralAtScale Q w) (hpi : ∀ e, integralAtScale Q (p e))
    (hRoom : 0 < w → G.m+G.m-Module.finrank ℚ ((G.moveCuts r).tightSpan w p)+1 ≤ j) (done : Mix (Arcs G)) :
    ∃ xs : Mix (Arcs G), validMoveTrace G r D xs w p ∧
      InputBoundedWordFold Machine.moveTick (moveState G r p w done)
        (List.replicate j (moveJob G r D (moveTracePad G r original))) (moveState G r (fun _ => 0) 0 (done ++ xs)) := by
  induction j generalizing k Q p w done with
  | zero =>
    apply trace_zero G r D original 0 p w hp done
    by_contra he
    have h := hRoom (lt_of_le_of_ne hp.1.1 (Ne.symm he))
    omega
  | succ j ih =>
    by_cases hz : w = 0
    · exact trace_zero G r D original (j+1) p w hp done hz
    have hW : 0 < w := lt_of_le_of_ne hp.1.1 (Ne.symm hz)
    obtain ⟨Y,hY,hFace,hTick⟩ := Machine.runs_moveTick_positive G r D hD p w hW hp done (moveTracePad G r original)
    let C := G.moveCuts r
    let y := G.moveCandidate D Y
    let a := C.peelAmount w p y
    let q (e : Fin (G.m+G.m)) := p e-a*y e
    let mass := w-a
    obtain ⟨ha,haw,hRemain,_,_⟩ := C.peelAmount_spec hW hp.1 hFace
    have hEq := G.moveEqualities_sub hp.2 (G.moveCandidate_feasible hD hY.2.1 (Ne.symm hY.2.2.1)).2 (t := a)
    obtain ⟨B,hB,hBMax,hA,hMass,hP⟩ := G.move_peel_grid hD hY Q hwi hpi hFace
    have hDnext : 0 < Q*B := Nat.mul_pos hQ hB
    have hGrid : Q*B ≤ 2^(((G.packingNetwork r).capacityWord original).length + (3*(G.m+G.m+3))*(k+1)) := by
      calc
        _ ≤ _ := Nat.mul_le_mul hScale hBMax
        _ = _ := by rw [← pow_add]; congr 1; ring
    have hKr : (k+1)+j ≤ G.m+G.m+1 := by omega
    have hMassLe : mass ≤ 1 := (sub_le_self _ ha.le).trans hw
    have hRoom' (hm : 0 < mass) :
        G.m+G.m-Module.finrank ℚ (C.tightSpan mass q)+1 ≤ j := by
      have hInc := C.peel_increases_rank w p y hW hp.1 hFace (sub_pos.mp hm)
      have hRank := C.tightRank_le w p
      rw [Fintype.card_fin] at hRank
      have hRankNext := C.tightRank_le mass q
      rw [Fintype.card_fin] at hRankNext
      have hOld := hRoom hW
      change Module.finrank ℚ (C.tightSpan w p) < Module.finrank ℚ (C.tightSpan mass q) at hInc
      change G.m+G.m-Module.finrank ℚ (C.tightSpan w p)+1 ≤ j+1 at hOld
      omega
    obtain ⟨xs,hMix,hNext⟩ := ih (k+1) hKr (Q*B) hDnext hGrid q mass hMassLe ⟨hRemain,hEq⟩ hMass hP hRoom'
      (done ++ [(Y,a)])
    refine ⟨(Y,a)::xs,?_,?_⟩
    · refine ⟨?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨ha,hY⟩
        · exact hMix.1 z h
      · simp only [List.map_cons,List.sum_cons,hMix.2.1,mass]
        ring
      · intro e
        simp only [List.map_cons,List.sum_cons,hMix.2.2,q,y]
        ring
    · have hLimit : Q*B ≤ 2^(moveTraceBound G r original) := hGrid.trans
        (Nat.pow_le_pow_right (by decide) (by
          unfold moveTraceBound
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : k+1 ≤ G.m+G.m+1)) _))
      have hWidthW := rational_word_bound_on_scale _ _ hDnext hLimit mass hRemain.1 hMassLe hMass
      have hWidthP (e : Fin (G.m+G.m)) :=
        rational_word_bound_on_scale _ _ hDnext hLimit (q e) (RootedCuts.scaledFeasible_box hRemain e).1
          ((RootedCuts.scaledFeasible_box hRemain e).2.trans hMassLe) (hP e)
      have hWidthA := rational_word_bound_on_scale _ _ hDnext hLimit a ha.le (haw.trans hw) hA
      have hWidth := moveState_width G r D original p q w mass a Y done hWidthW hWidthP hWidthA
      rw [List.replicate_succ]
      simpa only [List.append_assoc,List.singleton_append,q,mass,a] using
        (WordFoldTrace.cons hTick hWidth hNext :
          InputBoundedWordFold Machine.moveTick (moveState G r p w done)
            (_ :: List.replicate j (moveJob G r D (moveTracePad G r original))) _)

theorem move_trace_start (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D)
    (p : Fin (G.m+G.m) → ℚ) (hp : G.moveScaled r D 1 p) :
    ∃ xs : Mix (Arcs G), validMoveTrace G r D xs 1 p ∧
      InputBoundedWordFold Machine.moveTick (moveState G r p 1 [])
        (List.replicate (G.m+G.m+1) (moveJob G r D (moveTracePad G r p))) (moveState G r (fun _ => 0) 0 xs) := by
  have hQ : 0 < capacityScale p := Finset.prod_pos fun e _ => (p e).pos
  have hW : integralAtScale (capacityScale p) 1 := ⟨capacityScale p,by simp⟩
  have hGrid : capacityScale p ≤ 2^(((G.packingNetwork r).capacityWord p).length+(3*(G.m+G.m+3))*0) := by
    rw [Nat.mul_zero,Nat.add_zero]
    exact (G.packingNetwork r).capacityScale_le_bits p
  obtain ⟨xs,h,hTrace⟩ := move_trace G r D hD p (G.m+G.m+1) 0
    (Nat.zero_add _).le (capacityScale p) hQ hGrid p 1 le_rfl hp hW (capacity_integral_at_scale p)
    (fun _ => Nat.add_le_add_right (Nat.sub_le _ _) _) []
  exact ⟨xs,h,by simpa only [List.nil_append] using hTrace⟩

end WeightedECSS
