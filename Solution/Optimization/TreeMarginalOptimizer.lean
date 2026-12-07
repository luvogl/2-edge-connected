module

public import Solution.Optimization.TreeMarginalLP

/-! Run the exact bounded LP optimizer and recover a compatible assignment. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.TreeConstraints

variable {V E S : Type} [Fintype V] [Fintype E] [Fintype S]

theorem optimize (T : TreeConstraints V E S) {n m : ℕ}
    (order : Fin n ≃ Coord (V := V) (E := E) (S := S))
    (eqOrder : Fin m ≃ Equation (V := V) (E := E) (S := S))
    (cost : Coord (V := V) (E := E) (S := S) → ℚ)
    (h : ∃ a : V → S, T.assignment a) :
    ∃ a : V → S, T.assignment a ∧
      (∀ d : V → S, T.assignment d → (∑ c, cost c * T.atom d c) ≤ ∑ c, cost c * T.atom a c) ∧
      Machine.optimizeLinearProgram.runs (T.marginalLP order eqOrder cost).word
        ((List.ofFn (T.atom a ∘ order)).flatMap ratWord) := by
  let lp := T.marginalLP order eqOrder cost
  have hLength : lp.1.length = n := List.length_ofFn
  have hRows : ∀ row ∈ lp.2, row.2.length = lp.1.length := by
    intro row hMem
    rcases List.mem_append.mp hMem with hRow | hRow
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hRow
      simp only [coordRows,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl <;> rw [hLength] <;> exact List.length_ofFn
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hRow
      simp only [equationRows,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl <;> rw [hLength] <;> exact List.length_ofFn
  let point (p : List ℚ) (c : Coord (V := V) (E := E) (S := S)) := p[(order.symm c).val]?.getD 0
  have hPoint (p : List ℚ) (hp : lp.feasible p) : List.ofFn (point p ∘ order) = p := by
    rw [show point p ∘ order = fun i : Fin n => p[i.val]?.getD 0 by
      funext i
      simp only [Function.comp_apply,point,Equiv.symm_apply_apply]]
    exact point_ofFn p (hp.1.trans hLength)
  have hBounds : lp.bounded := by
    refine ⟨1,?_⟩
    intro p hp x hx
    have hEqual := hPoint p hp
    have hScaled := (T.marginalLP_feasible order eqOrder cost (point p)).mp (by rwa [hEqual])
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (show x ∈ List.ofFn (point p ∘ order) by rwa [hEqual])
    rw [← hi]
    exact (abs_of_nonneg (hScaled.nonneg (order i))).trans_le (scaled_entry_le hScaled (order i))
  have hFeasible : ∃ p, lp.feasible p := by
    obtain ⟨a,ha⟩ := h
    exact ⟨_,(T.marginalLP_feasible order eqOrder cost (T.atom a)).mpr (T.atom_scaled a ha)⟩
  obtain ⟨p,hOpt,hLex,hRun⟩ := Machine.runs_optimizeLinearProgram lp hRows hBounds hFeasible
  let z := point p
  have hEqual : List.ofFn (z ∘ order) = p := hPoint p hOpt.1
  have hScaled := (T.marginalLP_feasible order eqOrder cost z).mp (hEqual ▸ hOpt.1)
  have hDot (y : Coord (V := V) (E := E) (S := S) → ℚ) :
      lpDot lp.1 (List.ofFn (y ∘ order)) = ∑ c, cost c * y c := dot_with_order order cost y
  have hBest (y : Coord (V := V) (E := E) (S := S) → ℚ) (hy : T.scaled 1 y) :
      (∑ c, cost c * y c) ≤ ∑ c, cost c * z c := by
    rw [← hDot y,← hDot z,hEqual]
    exact hOpt.2 _ ((T.marginalLP_feasible order eqOrder cost y).mpr hy)
  have hLexCoord (y : Coord (V := V) (E := E) (S := S) → ℚ) (hy : T.scaled 1 y)
      (hs : (∑ c, cost c * y c) = ∑ c, cost c * z c) (c : Coord (V := V) (E := E) (S := S))
      (he : ∀ d, (order.symm d).val < (order.symm c).val → y d = z d) : y c ≤ z c := by
    have hyDot : lpDot lp.1 (List.ofFn (y ∘ order)) = lpDot lp.1 p := by
      rw [← hEqual,hDot,hDot,hs]
    have hY : lp.optimal (List.ofFn (y ∘ order)) := ⟨(T.marginalLP_feasible order eqOrder cost y).mpr hy,
      fun j hj => hyDot ▸ (hOpt.2 j hj)⟩
    let i := order.symm c
    have hCompare := hLex _ hY ⟨i.val,i.isLt.trans_eq hLength.symm⟩ (fun j hj => by
      have hjn : j < n := hj.trans i.isLt
      have hEntry := he (order ⟨j,hjn⟩) (by simpa only [Equiv.symm_apply_apply] using hj)
      rw [List.getElem?_ofFn,dite_eq_left hjn,Option.getD_some]
      simpa only [Function.comp_apply,z,point,Equiv.symm_apply_apply] using hEntry)
    simpa only [List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,Function.comp_apply,
      Fin.eta,i,Equiv.apply_symm_apply,z,point] using hCompare
  obtain ⟨a,ha,hAtom⟩ := T.lex_optimal_assignment z cost hScaled (fun c => (order.symm c).val) hBest hLexCoord
  refine ⟨a,ha,?_,?_⟩
  · intro d hd
    rw [← hAtom]
    exact hBest _ (T.atom_scaled d hd)
  · rw [← hAtom,hEqual]
    exact hRun

end BoundedWeights.TreeConstraints
