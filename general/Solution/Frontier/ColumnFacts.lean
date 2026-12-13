module

public import Solution.Frontier.ColumnCuts
public import Solution.Frontier.ExpandedFrontier
import Mathlib.Tactic

/-! A nonempty expanded scope uniquely determines its catalogue data.
Consequently duplicate entries do not affect availability or deficient cuts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput
open Graph

variable (a : FrontierInput)

lemma candidate_cases {c : Candidate a} (hm : c ∈ a.catalogue) (hn : c.shore.Nonempty) :
    (∃ F ∈ a.G.clusters a.d, c = a.physicalCandidate F) ∨
      ∃ (e : E a.G), e ∈ a.heavyLabels ∧ c = a.artificialCandidate e := by
  rw [catalogue,List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨F,hF,he⟩ := List.mem_map.mp hm
    exact Or.inl ⟨F,(a.G.mem_hierarchyRows a.d F).mp hF,he.symm⟩
  · obtain ⟨e,he⟩ := List.mem_ofFn.mp hm
    refine Or.inr ⟨e,?_,he.symm⟩
    by_contra hh
    simp [← he,artificialCandidate,hh] at hn

lemma candidate_physical {c : Candidate a} (hm : c ∈ a.catalogue) (hn : c.shore.Nonempty) :
    c.physical = originalPart a.G a.heavyLabels c.shore := by
  rcases a.candidate_cases hm hn with ⟨F,_,rfl⟩ | ⟨e,he,rfl⟩
  · exact (originalPart_extended F).symm
  · rw [artificialCandidate,dite_eq_left he]
    exact (originalPart_middle e he).symm

lemma candidate_unique {c d : Candidate a} (hc : c ∈ a.catalogue) (hd : d ∈ a.catalogue)
    (hn : c.shore.Nonempty) (he : c.shore = d.shore) : c = d := by
  have hn' := he ▸ hn
  have hP : c.physical = d.physical := by
    rw [a.candidate_physical hc hn,a.candidate_physical hd hn',he]
  rcases a.candidate_cases hc hn with ⟨F,hF,rfl⟩ | ⟨e,hE,rfl⟩ <;>
    rcases a.candidate_cases hd hn' with ⟨D,hD,rfl⟩ | ⟨f,hJ,rfl⟩
  · change F = D at hP
    rw [hP]
  · rw [artificialCandidate,dite_eq_left hJ] at hP
    have hh : F = ∅ := hP
    exact (a.G.cluster_nonempty hF).ne_empty hh |>.elim
  · rw [artificialCandidate,dite_eq_left hE] at hP
    have hh : D = ∅ := hP.symm
    exact (a.G.cluster_nonempty hD).ne_empty hh |>.elim
  · have hh := he
    rw [artificialCandidate,dite_eq_left hE,artificialCandidate,dite_eq_left hJ] at hh
    have heq : e = f := middleVertex_injective a.G a.heavyLabels hE hJ (singleton_injective hh)
    rw [heq]

lemma candidate_removable {c : Candidate a} (hc : c ∈ a.catalogue) (hn : c.shore.Nonempty) :
    c.removable = true ↔ 1 < c.shore.card ∨ c.shore ∈ a.artificialStops := by
  rcases a.candidate_cases hc hn with ⟨F,hF,rfl⟩ | ⟨e,hE,rfl⟩
  · have hArt : (a.physicalCandidate F).shore ∉ a.artificialStops := by
      intro h
      obtain ⟨i,_,hEq⟩ := mem_image.mp h
      change {middleVertex a.G a.heavyLabels i.val i.property} = extendedShore a.G a.heavyLabels F at hEq
      have hh := congrArg (originalPart a.G a.heavyLabels) hEq
      rw [originalPart_middle,originalPart_extended] at hh
      exact (a.G.cluster_nonempty hF).ne_empty hh.symm
    change decide (1 < F.card) = true ↔ 1 < (extendedShore a.G a.heavyLabels F).card ∨ _
    rw [decide_eq_true_eq,or_iff_left hArt]
    constructor
    · intro h
      exact h.trans_le (Finset.card_le_card_of_injOn (originalVertex a.G a.heavyLabels)
        (fun v hv => (original_mem_extended _ _ _ _).mpr hv) (originalVertex_injective _ _).injOn)
    · intro h
      by_contra hh
      have hCard := (a.G.cluster_nonempty hF).card_pos
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show F.card = 1 by omega)
      rw [a.extended_singleton,card_singleton] at h
      exact Nat.lt_irrefl _ h
  · rw [artificialCandidate,dite_eq_left hE]
    exact iff_of_true rfl (Or.inr ((subdivision_stop_mem hE).mpr (mem_univ _)))

namespace GuessJob
variable (x : GuessJob)

lemma column_good (i : x.Column) : (x.column i).Nonempty :=
  (x.a.demandFamily x.guess).nonempty _ (familyMember_mem _ _)

lemma record_good (i : x.Column) : (x.columnRecord i).shore.Nonempty :=
  (x.columnRecord_shore i).symm ▸ x.column_good i

lemma record_mem (i : x.Column) : x.columnRecord i ∈ x.a.catalogue := List.get_mem _ _

lemma physical_eq (i : x.Column) :
    (x.columnRecord i).physical = originalPart x.a.G x.a.heavyLabels (x.column i) := by
  rw [x.a.candidate_physical (x.record_mem i) (x.record_good i),x.columnRecord_shore]

lemma enabled_iff (i : x.Column) : x.enabled i = true ↔ x.column i ∈ x.a.allowed x.guess := by
  constructor
  · intro hm
    have h := (x.keep_iff.mp hm).2
    exact x.columnRecord_shore i ▸ h
  · intro hm
    obtain ⟨c,hc,hAllow,hScope⟩ := x.a.possible_from_catalogue.mp (mem_filter.mp hm).1
    have he := x.a.candidate_unique (x.record_mem i) hc (x.record_good i)
      ((x.columnRecord_shore i).trans hScope.symm)
    apply x.keep_iff.mpr
    change (x.columnRecord i).allowed = true ∧ (x.columnRecord i).shore ∈ x.a.allowed x.guess
    exact ⟨he.symm ▸ hAllow,(x.columnRecord_shore i).symm ▸ hm⟩

lemma test_iff (i : x.Column) : x.test i = true ↔ x.column i ∈ x.a.tested x.guess := by
  simp only [test,Bool.and_eq_true_iff,enabled_iff,x.a.candidate_removable (x.record_mem i) (x.record_good i),
    Candidate.cut,tested,mem_filter]
  have h := congrArg (fun F => (x.a.detects F).reply.isSome) (x.columnRecord_shore i)
  rw [h,x.columnRecord_shore i]
  exact and_assoc

end GuessJob
end WeightedECSS.Frontier.FrontierInput
