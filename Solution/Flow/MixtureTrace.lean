module

public import Solution.Flow.MixtureBounds
public import Solution.Flow.PeelRank
public import Solution.Machines.WordFolds
import all Solution.Flow.FlowEncodingBounds

/-! Run the peeling loop for at most one more iteration than the number of arcs. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

open Flow

@[expose] def RootedPurchaseNetwork.validMixture (N : RootedPurchaseNetwork) (xs : List N.PeelItem)
    (w : ℚ) (p : Fin N.m → ℚ) : Prop :=
  (∀ a ∈ xs, 0 < a.2 ∧ (∀ e, a.1 e = 0 ∨ a.1 e = 1) ∧ N.cutSystem.scaledFeasible 1 a.1) ∧
  (xs.map Prod.snd).sum = w ∧ ∀ e, (xs.map fun a => a.2*a.1 e).sum = p e

@[expose] def RootedPurchaseNetwork.mixtureJob (N : RootedPurchaseNetwork) (original : Fin N.m → ℚ) : Word :=
  frameWord N.word (N.mixturePad original)

private lemma zero_tick_trace (N : RootedPurchaseNetwork) (original : Fin N.m → ℚ) (done : List N.PeelItem) (j : ℕ) :
    InputBoundedWordFold Machine.mixtureTick (N.mixtureState (fun _ => 0) 0 done)
      (List.replicate j (N.mixtureJob original)) (N.mixtureState (fun _ => 0) 0 done) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    rw [List.replicate_succ]
    exact .cons (Machine.runs_mixtureTick_zero N _ done (N.mixturePad original)) (Nat.le_add_right _ _) ih

private lemma mixture_trace_zero (N : RootedPurchaseNetwork) (original : Fin N.m → ℚ) (j : ℕ)
    (p : Fin N.m → ℚ) (w : ℚ) (hp : N.cutSystem.scaledFeasible w p) (done : List N.PeelItem) (hz : w = 0) :
      ∃ xs : List N.PeelItem, xs.length ≤ j ∧ N.validMixture xs w p ∧
        InputBoundedWordFold Machine.mixtureTick (N.mixtureState p w done) (List.replicate j (N.mixtureJob original))
          (N.mixtureState (fun _ => 0) 0 (done ++ xs)) := by
  have hP0 : p = fun _ => 0 := by
    funext e
    obtain ⟨h0,h1⟩ := RootedCuts.scaledFeasible_box hp e
    exact le_antisymm (hz ▸ h1) h0
  exact ⟨[],by simp,by simp [RootedPurchaseNetwork.validMixture,hz,hP0],
    by simpa only [hz,hP0,List.append_nil] using zero_tick_trace N original done j⟩

theorem RootedPurchaseNetwork.mixture_trace (N : RootedPurchaseNetwork)
    (hEnabled : ∀ e, N.enabled e = true) (hPrice : ∀ e, N.price e = 0) (hDemand : N.demand = 2)
    (original : Fin N.m → ℚ) (j k : ℕ) (hj : k+j ≤ N.m+1) (D : ℕ) (hD : 0 < D)
    (hScale : D ≤ 2^((N.capacityWord original).length + (N.m+3)*k))
    (p : Fin N.m → ℚ) (w : ℚ) (hw : w ≤ 1) (hp : N.cutSystem.scaledFeasible w p)
    (hwi : integralAtScale D w) (hpi : ∀ e, integralAtScale D (p e))
    (hRoom : 0 < w → N.m-Module.finrank ℚ (N.cutSystem.tightSpan w p)+1 ≤ j) (done : List N.PeelItem) :
    ∃ xs : List N.PeelItem, xs.length ≤ j ∧ N.validMixture xs w p ∧
      InputBoundedWordFold Machine.mixtureTick (N.mixtureState p w done) (List.replicate j (N.mixtureJob original))
        (N.mixtureState (fun _ => 0) 0 (done ++ xs)) := by
  induction j generalizing k D p w done with
  | zero =>
    apply mixture_trace_zero N original 0 p w hp done
    by_contra he
    have h := hRoom (lt_of_le_of_ne hp.1 (Ne.symm he))
    omega
  | succ j ih =>
    by_cases hz : w = 0
    · exact mixture_trace_zero N original (j+1) p w hp done hz
    have hW : 0 < w := lt_of_le_of_ne hp.1 (Ne.symm hz)
    obtain ⟨y,hBinary,hFace,hTick⟩ :=
      Machine.runs_mixtureTick_positive N hEnabled hPrice hDemand p w hW hp done (N.mixturePad original)
    let a := N.cutSystem.peelAmount w p y
    let q (e : Fin N.m) := p e-a*y e
    let mass := w-a
    obtain ⟨ha,haw,hRemain,_,_⟩ := N.cutSystem.peelAmount_spec hW hp hFace
    obtain ⟨d,hd,hdMax,hA,hMass,hQ⟩ := N.cutSystem.peel_preserves_scale D hwi hpi hFace hBinary
    have hdMax' : d ≤ N.m+3 := by
      simpa only [RootedPurchaseNetwork.cutSystem,Fintype.card_fin,hDemand,show (2:ℤ).natAbs = 2 from rfl] using hdMax
    have hDnext : 0 < D*d := Nat.mul_pos hD hd
    have hGrid : D*d ≤ 2^((N.capacityWord original).length + (N.m+3)*(k+1)) := by
      calc
        _ ≤ 2^((N.capacityWord original).length + (N.m+3)*k)*2^(N.m+3) :=
          Nat.mul_le_mul hScale (hdMax'.trans (Nat.lt_two_pow_self.le))
        _ = _ := by rw [← pow_add,Nat.mul_succ,Nat.add_assoc]
    have hKr : (k+1)+j ≤ N.m+1 := by omega
    have hMassLe : mass ≤ 1 := (sub_le_self _ ha.le).trans hw
    have hRoom' (hm : 0 < mass) :
        N.m-Module.finrank ℚ (N.cutSystem.tightSpan mass q)+1 ≤ j := by
      have hInc := N.cutSystem.peel_increases_rank w p y hW hp hFace (sub_pos.mp hm)
      have hRank := N.cutSystem.tightRank_le w p
      rw [Fintype.card_fin] at hRank
      have hRankNext := N.cutSystem.tightRank_le mass q
      rw [Fintype.card_fin] at hRankNext
      have hOld := hRoom hW
      change Module.finrank ℚ (N.cutSystem.tightSpan w p) < Module.finrank ℚ (N.cutSystem.tightSpan mass q) at hInc
      omega
    obtain ⟨xs,hLen,hMix,hNext⟩ := ih (k+1) hKr (D*d) hDnext hGrid q mass hMassLe hRemain hMass hQ hRoom'
      (done ++ [(y,a)])
    refine ⟨(y,a)::xs,by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hLen,?_,?_⟩
    · refine ⟨?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨ha,hBinary,hFace.1⟩
        · exact hMix.1 z h
      · simp only [List.map_cons,List.sum_cons,hMix.2.1,mass]
        ring
      · intro e
        simp only [List.map_cons,List.sum_cons,hMix.2.2,q]
        ring
    · have hLimit : D*d ≤ 2^(N.mixtureBound original) := hGrid.trans
        (Nat.pow_le_pow_right (by decide) (by
          unfold mixtureBound
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : k+1 ≤ N.m+1)) _))
      have hWidthW := rational_word_bound_on_scale _ _ hDnext hLimit mass hRemain.1 hMassLe hMass
      have hWidthP (e : Fin N.m) :=
        rational_word_bound_on_scale _ _ hDnext hLimit (q e) (RootedCuts.scaledFeasible_box hRemain e).1
          ((RootedCuts.scaledFeasible_box hRemain e).2.trans hMassLe) (hQ e)
      have hWidthA := rational_word_bound_on_scale _ _ hDnext hLimit a ha.le (haw.trans hw) hA
      have hWidth := N.mixtureTick_width original p q w mass a y done hWidthW hWidthP hWidthA
      have h : InputBoundedWordFold Machine.mixtureTick (N.mixtureState p w done)
          (N.mixtureJob original :: List.replicate j (N.mixtureJob original))
          (N.mixtureState (fun _ => 0) 0 ((done ++ [(y,a)]) ++ xs)) := .cons hTick hWidth hNext
      simpa only [List.replicate_succ,RootedPurchaseNetwork.mixtureJob,List.append_assoc,List.singleton_append,q,mass,a] using h

theorem RootedPurchaseNetwork.mixture_trace_start (N : RootedPurchaseNetwork)
    (hEnabled : ∀ e, N.enabled e = true) (hPrice : ∀ e, N.price e = 0) (hDemand : N.demand = 2)
    (p : Fin N.m → ℚ) (hp : N.cutSystem.scaledFeasible 1 p) :
    ∃ xs : List N.PeelItem, xs.length ≤ N.m+1 ∧ N.validMixture xs 1 p ∧
      InputBoundedWordFold Machine.mixtureTick (N.mixtureState p 1 []) (List.replicate (N.m+1) (N.mixtureJob p))
        (N.mixtureState (fun _ => 0) 0 xs) := by
  have hD : 0 < capacityScale p := Finset.prod_pos fun e _ => (p e).pos
  have hW : integralAtScale (capacityScale p) 1 := ⟨capacityScale p,by simp⟩
  have hGrid : capacityScale p ≤ 2^((N.capacityWord p).length+(N.m+3)*0) := by
    simpa only [Nat.mul_zero,Nat.add_zero] using N.capacityScale_le_bits p
  obtain ⟨xs,hLen,h,hTrace⟩ := N.mixture_trace hEnabled hPrice hDemand p (N.m+1) 0
    (Nat.zero_add _).le (capacityScale p) hD hGrid p 1 le_rfl hp hW (capacity_integral_at_scale p)
    (fun _ => Nat.add_le_add_right (Nat.sub_le _ _) _) []
  exact ⟨xs,hLen,h,by simpa only [List.nil_append] using hTrace⟩

end BoundedWeights
