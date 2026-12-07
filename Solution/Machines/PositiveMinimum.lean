module

public import Solution.Machines.Batch
import Solution.Machines.BitQueries
import Solution.Machines.Composition
import Solution.Machines.Conditional
import Solution.Machines.FrameOperations
import Solution.Machines.RationalComparison
import Solution.Machines.WordFolds
import Solution.Machines.WordTransforms

/-! Find the least strictly positive rational in a framed batch. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

@[expose] def choosePositiveRat (a b : ℚ) : ℚ := if 0 < b ∧ (a = 0 ∨ b < a) then b else a

private noncomputable def minimumPriceStep : Machine :=
  let a := Machine.keepFrameContext
  let b := Machine.takeFramePayload
  let zero := Machine.mapWord (fun _ => []) (ratWord 0)
  let positive := (zero.concatOutput b).compose Machine.lessRat
  let zeroA := ((zero.concatOutput a).compose Machine.lessRat).negateBit
  let lt := (b.concatOutput a).compose Machine.lessRat
  (positive.andQuery (zeroA.orQuery lt)).chooseQuery b a

private lemma choosePositiveRat_nonneg {a b : ℚ} (ha : 0 ≤ a) : 0 ≤ choosePositiveRat a b := by
  unfold choosePositiveRat
  split
  · exact le_of_lt ‹0 < b ∧ _›.1
  · exact ha

private lemma runs_minimumPriceStep (a b : ℚ) (ha : 0 ≤ a) :
    minimumPriceStep.runs (frameWord (ratWord a) (ratWord b)) (ratWord (choosePositiveRat a b)) := by
  let p := ratWord a
  let q := ratWord b
  let input := frameWord p q
  have hA := Machine.runs_keepFrameContext p q
  have hB := Machine.runs_takeFramePayload p q
  have hz := Machine.runs_mapWord (fun _ => []) (ratWord 0) input
  have hempty : input.flatMap (fun _ => ([] : Word)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)
  rw [hempty,List.nil_append] at hz
  have hPos := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hz hB) (Machine.runs_lessRat 0 b)
  have hZero := Machine.runs_negateBit _
    (Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hz hA) (Machine.runs_lessRat 0 a))
  have hLt := Machine.runs_compose _ _ _ _ _ (Machine.runs_concatOutput _ _ input _ _ hB hA) (Machine.runs_lessRat b a)
  have h := Machine.runs_andQuery _ _ hPos (Machine.runs_orQuery _ _ hZero hLt)
  have hFlag : (decide (0 < b) && (!decide (0 < a) || decide (b < a))) = decide (0 < b ∧ (a = 0 ∨ b < a)) := by
    simp only [← decide_not,← Bool.decide_and,← Bool.decide_or,decide_eq_decide]
    have he : ¬0 < a ↔ a = 0 := ⟨fun hh => le_antisymm (le_of_not_gt hh) ha,fun h => h ▸ lt_irrefl _⟩
    rw [he]
  rw [hFlag] at h
  exact Machine.runs_chooseQuery _ _ _ h
    (fun hb => by simpa only [choosePositiveRat,ite_eq_left (of_decide_eq_true hb)] using hB)
    (fun hb => by simpa only [choosePositiveRat,ite_eq_right (of_decide_eq_false hb)] using hA)

private lemma minimumPrice_trace (l : List ℚ) (a : ℚ) (ha : 0 ≤ a) :
    InputBoundedWordFold minimumPriceStep (ratWord a) (l.map ratWord) (ratWord (l.foldl choosePositiveRat a)) := by
  induction l generalizing a with
  | nil => exact .nil _
  | cons b l ih =>
    refine .cons (runs_minimumPriceStep a b ha) ?_ (ih _ (choosePositiveRat_nonneg ha))
    unfold choosePositiveRat
    split <;> omega

lemma minimumPositiveRat_spec (l : List ℚ) (a : ℚ) (ha : 0 ≤ a) :
    let b := l.foldl choosePositiveRat a
    (b = 0 ∧ ¬ ∃ r ∈ a :: l, 0 < r) ∨ (0 < b ∧ b ∈ a :: l ∧ ∀ r ∈ a :: l, 0 < r → b ≤ r) := by
  induction l generalizing a with
  | nil =>
    by_cases hp : 0 < a
    · exact Or.inr ⟨hp,by simp,by simp⟩
    · exact Or.inl ⟨le_antisymm (le_of_not_gt hp) ha,by simpa using hp⟩
  | cons x l ih =>
    let t := choosePositiveRat a x
    have htn := choosePositiveRat_nonneg (b := x) ha
    simp only [List.foldl_cons]
    obtain h | h := ih t htn
    · left
      refine ⟨h.1,?_⟩
      rintro ⟨r,hr,hp⟩
      have ht : ¬0 < t := fun ht => h.2 ⟨t,List.mem_cons_self,ht⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · by_cases hx : 0 < x ∧ (r = 0 ∨ x < r)
        · exact ht (by simpa only [t,choosePositiveRat,ite_eq_left hx] using hx.1)
        · exact ht (by simpa only [t,choosePositiveRat,ite_eq_right hx] using hp)
      · rcases List.mem_cons.mp hr with rfl | hr
        · by_cases hx : 0 < r ∧ (a = 0 ∨ r < a)
          · exact ht (by simpa only [t,choosePositiveRat,ite_eq_left hx] using hp)
          · have hA : 0 < a := lt_of_le_of_ne ha (fun hA => hx ⟨hp,Or.inl hA.symm⟩)
            exact ht (by simpa only [t,choosePositiveRat,ite_eq_right hx] using hA)
        · exact h.2 ⟨r,List.mem_cons_of_mem _ hr,hp⟩
    · right
      refine ⟨h.1,?_,?_⟩
      · rcases List.mem_cons.mp h.2.1 with hSame | hr
        · rw [hSame]
          by_cases hx : 0 < x ∧ (a = 0 ∨ x < a) <;> simp [t,choosePositiveRat,hx]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
      · intro r hr hp
        rcases List.mem_cons.mp hr with rfl | hr
        · have hTpos : 0 < t := by
            by_cases hx : 0 < x ∧ (r = 0 ∨ x < r)
            · exact show 0 < t from by simpa only [t,choosePositiveRat,ite_eq_left hx] using hx.1
            · simpa only [t,choosePositiveRat,ite_eq_right hx] using hp
          have hTle : t ≤ r := by
            by_cases hx : 0 < x ∧ (r = 0 ∨ x < r)
            · have hLt : x ≤ r := hx.2.elim (fun h => (ne_of_gt hp h).elim) le_of_lt
              simpa only [t,choosePositiveRat,ite_eq_left hx] using hLt
            · simp [t,choosePositiveRat,hx]
          exact (h.2.2 t List.mem_cons_self hTpos).trans hTle
        · rcases List.mem_cons.mp hr with rfl | hr
          · by_cases hx : 0 < r ∧ (a = 0 ∨ r < a)
            · simpa only [t,choosePositiveRat,ite_eq_left hx] using h.2.2 t List.mem_cons_self (by
                simpa only [t,choosePositiveRat,ite_eq_left hx] using hp)
            · have hA : 0 < a := lt_of_le_of_ne ha fun hA => hx ⟨hp,Or.inl hA.symm⟩
              have hLe : a ≤ r := le_of_not_gt (fun h => hx ⟨hp,Or.inr h⟩)
              exact (h.2.2 t List.mem_cons_self (by simpa only [t,choosePositiveRat,ite_eq_right hx] using hA)).trans
                (by simpa only [t,choosePositiveRat,ite_eq_right hx] using hLe)
          · exact h.2.2 r (List.mem_cons_of_mem _ hr) hp

/-- Return zero if the batch contains no strictly positive rational. -/
noncomputable def Machine.minimumPositiveRat : Machine :=
  ((Machine.mapWord (fun _ => []) (ratWord 0)).pairOutput Machine.identityWord).compose
    (Machine.foldWords minimumPriceStep)

theorem Machine.runs_minimumPositiveRat (xs : List ℚ) :
    Machine.minimumPositiveRat.runs (wordBatch (xs.map ratWord)) (ratWord (xs.foldl choosePositiveRat 0)) := by
  let w := wordBatch (xs.map ratWord)
  have hInit := Machine.runs_mapWord (fun _ => []) (ratWord 0) w
  rw [List.flatMap_eq_nil_iff.mpr (by simp),List.nil_append] at hInit
  exact Machine.runs_compose _ _ _ _ _ (Machine.runs_pairOutput _ _ w _ _ hInit (Machine.runs_identityWord w))
    (Machine.runs_foldWords_inputBounded _ _ _ _ (minimumPrice_trace xs 0 le_rfl))

lemma minimumPositiveRat_eq_min {xs : List ℚ} {d : ℚ} (hp : ∀ x ∈ xs, 0 < x)
    (hm : xs.min? = some d) : xs.foldl choosePositiveRat 0 = d := by
  obtain ⟨hd,hmin⟩ := List.min?_eq_some_iff.mp hm
  have hdpos := hp d hd
  obtain h | h := minimumPositiveRat_spec xs 0 le_rfl
  · exact (h.2 ⟨d,List.mem_cons_of_mem _ hd,hdpos⟩).elim
  · exact le_antisymm (h.2.2 d (List.mem_cons_of_mem _ hd) hdpos)
      (hmin _ ((List.mem_cons.mp h.2.1).resolve_left h.1.ne'))

end BoundedWeights
