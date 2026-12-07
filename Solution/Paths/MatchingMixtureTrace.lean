module

public import Solution.Paths.MatchingMixtureBounds
public import Solution.Machines.WordFolds
import Mathlib.Tactic.Linarith

/-! Bound the number of peels and telescope the mixture weights and marginals. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Flow

abbrev MatchingLaw {m : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (xs : List (MatchingPeelItem m)) (w : ℚ) (p : Fin m → ℚ) : Prop :=
  (∀ a ∈ xs, 0 < a.2 ∧ (∀ e, a.1 e = 0 ∨ a.1 e = 1) ∧ B.scaledFeasible 1 a.1) ∧
  (xs.map Prod.snd).sum = w ∧ ∀ e, (xs.map fun a => a.2*a.1 e).sum = p e

private lemma noMass_trace {m : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (fuel : ℕ) (p : Fin m → ℚ) (hp : B.scaledFeasible 0 p)
    (done : List (MatchingPeelItem m)) (job : Word) :
    ∃ xs, xs.length ≤ fuel ∧ MatchingLaw B xs 0 p ∧
      InputBoundedWordFold Machine.matchingMixtureTick (matchingMixtureState p 0 done) (List.replicate fuel job)
        (matchingMixtureState (fun _ => 0) 0 (done ++ xs)) := by
  have hz : p = fun _ => 0 := by
    funext e
    exact le_antisymm (B.scaledFeasible_box hp e).2 (B.scaledFeasible_box hp e).1
  refine ⟨[],by simp,by simp [MatchingLaw,hz],?_⟩
  rw [List.append_nil,← hz]
  induction fuel with
  | zero => exact .nil _
  | succ fuel ih =>
    rw [List.replicate_succ]
    exact .cons (Machine.runs_matchingMixtureTick_done p done job) (Nat.le_add_right _ _) ih

@[expose] def MatchingSystem.mixtureJob {m n : ℕ} {L R : Type} (B : MatchingSystem (Fin m) L R)
    (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R)) (original : Fin m → ℚ) : Word :=
  frameWord (B.matchingTable order) (matchingMixturePad original)

theorem MatchingSystem.mixture_trace {m n : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (B : MatchingSystem (Fin m) L R) (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (original : Fin m → ℚ) (D : ℕ) (hD : 0 < D) (hScale : D ≤ 2^((vectorWord original).length))
    (fuel : ℕ) (w : ℚ) (p : Fin m → ℚ) (hW : w ≤ 1) (hp : B.scaledFeasible w p)
    (hWGrid : integralAtScale D w) (hPGrid : ∀ a, integralAtScale D (p a))
    (hRoom : 0 < w → n - (B.tight w p).card + 1 ≤ fuel) (done : List (MatchingPeelItem m)) :
    ∃ xs, xs.length ≤ fuel ∧ MatchingLaw B xs w p ∧
      InputBoundedWordFold Machine.matchingMixtureTick (matchingMixtureState p w done)
        (List.replicate fuel (B.mixtureJob order original)) (matchingMixtureState (fun _ => 0) 0 (done ++ xs)) := by
  have hCount : Fintype.card (MatchingSystem.Row (A := Fin m) (L := L) (R := R)) = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr order).symm
  have hCard (r : ℚ) (x : Fin m → ℚ) : (B.tight r x).card ≤ n :=
    (card_le_univ _).trans_eq hCount
  induction fuel generalizing w p done with
  | zero =>
    have hw : w = 0 := by
      by_contra hz
      have h := hRoom (lt_of_le_of_ne (hp (.inl ())) (Ne.symm hz))
      omega
    subst w
    exact noMass_trace B 0 p hp done _
  | succ fuel ih =>
    by_cases h0 : w = 0
    · subst w
      exact noMass_trace B (fuel+1) p hp done _
    have hw : 0 < w := lt_of_le_of_ne (hp (.inl ())) (Ne.symm h0)
    obtain ⟨y,hy,hBinary,hTick⟩ := Machine.runs_matchingMixtureTick B order w p hw hp done (matchingMixturePad original)
    let a := B.peelAmount w p y
    let w' := w-a
    let q := fun e => p e-a*y e
    obtain ⟨hA,hA_le,hQ,_,_⟩ := B.peelAmount_spec hp hy hBinary
    obtain ⟨hAGrid,hW'Grid,hQGrid⟩ := B.peel_grid hWGrid hPGrid hBinary
    have hW' : w' ≤ 1 := (sub_le_self _ hA.le).trans hW
    have hRoom' : 0 < w' → n - (B.tight w' q).card+1 ≤ fuel := by
      intro _
      have hBound := hRoom hw
      have hProgress := B.peel_tight_progress hp hy hBinary
      change (B.tight w p).card < (B.tight w' q).card at hProgress
      have hc := hCard w' q
      omega
    obtain ⟨xs,hLen,hm,hNext⟩ := ih w' q hW' hQ hW'Grid hQGrid hRoom' (done ++ [(y,a)])
    refine ⟨(y,a)::xs,by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hLen,?_,?_⟩
    · refine ⟨?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hA,hBinary,hy.1⟩
        · exact hm.1 z hz
      · simp only [List.map_cons,List.sum_cons,hm.2.1,w']
        ring
      · intro e
        simp only [List.map_cons,List.sum_cons,hm.2.2,q]
        ring
    · have hWidthW := rational_word_bound_on_scale D _ hD hScale w' (hQ (.inl ())) hW' hW'Grid
      have hWidthP (e : Fin m) := rational_word_bound_on_scale D _ hD hScale (q e)
        (B.scaledFeasible_box hQ e).1 ((B.scaledFeasible_box hQ e).2.trans hW') (hQGrid e)
      have hWidthA := rational_word_bound_on_scale D _ hD hScale a hA.le (hA_le.trans hW) hAGrid
      have hWidth := matchingTick_width original p q y w w' a done (B.matchingTable order) hWidthW hWidthP hWidthA
      have ht : InputBoundedWordFold Machine.matchingMixtureTick (matchingMixtureState p w done)
          (B.mixtureJob order original :: List.replicate fuel (B.mixtureJob order original))
          (matchingMixtureState (fun _ => 0) 0 ((done ++ [(y,a)]) ++ xs)) :=
        .cons hTick hWidth hNext
      simpa only [List.replicate_succ,List.append_assoc,List.singleton_append] using ht

theorem MatchingSystem.mixture_trace_start {m n : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (B : MatchingSystem (Fin m) L R) (order : Fin n ≃ MatchingSystem.Row (A := Fin m) (L := L) (R := R))
    (p : Fin m → ℚ) (hp : B.scaledFeasible 1 p) :
    ∃ xs, xs.length ≤ n+1 ∧ MatchingLaw B xs 1 p ∧
      InputBoundedWordFold Machine.matchingMixtureTick (matchingMixtureState p 1 [])
        (List.replicate (n+1) (B.mixtureJob order p)) (matchingMixtureState (fun _ => 0) 0 xs) := by
  have hD : 0 < capacityScale p := Finset.prod_pos fun e _ => (p e).pos
  have hGrid : integralAtScale (capacityScale p) 1 := ⟨capacityScale p,by simp⟩
  obtain ⟨xs,hl,hm,ht⟩ := B.mixture_trace order p (capacityScale p) hD (capacityScale_le_vectorWord p)
    (n+1) 1 p le_rfl hp hGrid (capacity_integral_at_scale p)
    (fun _ => Nat.add_le_add_right (Nat.sub_le _ _) _) []
  exact ⟨xs,hl,hm,by simpa only [List.nil_append] using ht⟩

end BoundedWeights
