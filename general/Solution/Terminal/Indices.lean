module

public import Solution.Terminal.Histories
public import Solution.Ascending.WorkingLeaves
import Mathlib.Tactic

/-! A ready history supplies the terminal data at each candidate block. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem exists_terminalAt {t : Trace G} {i : ℕ} (h : a.ready t i) (C : Shore G) :
    ∃ T, a.terminalAt t i C T := by
  let A := t.entry i
  let W := a.candidateBlocks i A C
  let L := a.candidates i A C
  obtain ⟨_,_,_,_,_,hpre,hinv,_⟩ := h
  let condition (B : Shore G) (d : ℕ) (Q : Penalty G) :=
    if G.cut A B = ∅ then
      d = 2 ∧ Q = ⟨(G.cut (a.rest i \ L) B).sort (· ≤ ·), []⟩
    else
      d = 1 ∧ ∃ v ∈ a.kids i C, a.eligibleChild i v ∧ B ∈ a.leaves i A v ∧
        ∃ P, a.entryPenalty t i B P ∧ a.cert i A B (penaltyBound (age t i) (v ∈ t.flags i) - rho) P ∧
          Q = ⟨P.coords ++ (G.cut ((a.reserve i A ∪ a.rest i) \ L) B).sort (· ≤ ·), P.cuts⟩
  have hex (B : Shore G) (hB : B ∈ W) : ∃ K : ℕ × Penalty G, condition B K.1 K.2 := by
    obtain ⟨v,hv,hBv⟩ := mem_biUnion.mp hB
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have hv' : v ∈ a.parts i := (mem_filter.mp hv).1
    by_cases hcut : G.cut A B = ∅
    · exact ⟨(2,⟨(G.cut (a.rest i \ L) B).sort (· ≤ ·),[]⟩),by simp [condition,hcut]⟩
    · have hleaf : B ∈ a.leaves i A v := by
        obtain ⟨hblock,hcnt⟩ := mem_filter.mp hBv
        exact mem_filter.mpr ⟨hblock,by
          have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hcut)
          omega⟩
      obtain ⟨P,hP,hcert⟩ := hinv v hv' B (a.leaf_exposed hleaf)
        (a.leaf_crosses_internal hpre hv' hleaf)
      refine ⟨(1,⟨P.coords ++ (G.cut ((a.reserve i A ∪ a.rest i) \ L) B).sort (· ≤ ·),P.cuts⟩),?_⟩
      simp only [condition,hcut,ite_false,true_and]
      exact ⟨v,hv,he,hleaf,P,hP,hcert,rfl⟩
  let values (B : Shore G) : ℕ × Penalty G :=
    if hB : B ∈ W then (hex B hB).choose else (0,⟨[],[]⟩)
  let T : Terminal G := ⟨W,L,fun B => (values B).1,fun B => (values B).2⟩
  refine ⟨T,rfl,rfl,?_,?_⟩
  · intro B hB
    have hn : B ∉ W := hB
    simp [T,values,hn]
  · intro B hB
    have hw : B ∈ W := hB
    change condition B (values B).1 (values B).2
    rw [show values B = (hex B hw).choose by simp [values,hw]]
    exact (hex B hw).choose_spec

end WeightedECSS.Graph.Climb
