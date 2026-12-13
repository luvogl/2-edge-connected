module

public import Model

/-! A machine has at most one output on each input. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

private theorem fixed_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] (none : Option σ) = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem halt_unique {σ : Type} (f : σ → Option σ) (a b c : σ)
    (hb : f b = none) (hc : f c = none)
    (m n : ℕ) (hm : (flip bind f)^[m] (some a) = some b)
    (hn : (flip bind f)^[n] (some a) = some c) : b = c := by
  have cmp (b c : σ) (hb : f b = none) (m n : ℕ) (h : m ≤ n)
      (hm : (flip bind f)^[m] (some a) = some b)
      (hn : (flip bind f)^[n] (some a) = some c) : b = c := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply,hm] at hn
    cases k with
    | zero => exact Option.some.inj hn
    | succ k =>
      rw [Function.iterate_succ_apply] at hn
      have hh : flip bind f (some b) = none := hb
      rw [hh,fixed_none] at hn
      contradiction
  rcases le_total m n with h | h
  · exact cmp b c hb m n h hm hn
  · exact (cmp c b hc n m h hn hm).symm

theorem Machine.runs_unique (M : Machine) {input first second : Word}
    (hfirst : M.runs input first) (hsecond : M.runs input second) : first = second := by
  obtain ⟨h₁⟩ := hfirst
  obtain ⟨h₂⟩ := hsecond
  let b := Turing.haltList M.tm (first.map M.outputAlphabet.symm)
  let c := Turing.haltList M.tm (second.map M.outputAlphabet.symm)
  have he : b = c := halt_unique M.tm.step
    (Turing.initList M.tm (input.map M.inputAlphabet.symm)) b c rfl rfl
    h₁.steps h₂.steps h₁.evals_in_steps h₂.evals_in_steps
  have hs := congrArg (fun s : M.tm.Cfg => s.stk M.tm.k₁) he
  have hr (l : Word) : (Turing.haltList M.tm (l.map M.outputAlphabet.symm)).stk M.tm.k₁ =
      l.map M.outputAlphabet.symm := by
    simp [Turing.haltList]
  change (Turing.haltList M.tm (first.map M.outputAlphabet.symm)).stk M.tm.k₁ =
    (Turing.haltList M.tm (second.map M.outputAlphabet.symm)).stk M.tm.k₁ at hs
  rw [hr,hr] at hs
  exact List.map_injective_iff.mpr M.outputAlphabet.symm.injective hs

theorem setWord_injective {n : ℕ} : Function.Injective (@setWord n) := by
  intro A B h
  ext i
  have hi : i.val < (setWord A).length := by simpa only [setWord,List.length_ofFn] using i.isLt
  have he := List.getElem_of_eq h hi
  simp only [setWord,List.getElem_ofFn,Fin.eta] at he
  exact decide_eq_decide.mp he

end WeightedECSS
