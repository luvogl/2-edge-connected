module

public import Solution.Optimization.ExactLP.Machines.Composition
public import Solution.Optimization.ExactLP.Slack.LPCertificate
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.Composition
import all Solution.Optimization.ExactLP.Slack.LPCertificate

/-! # Least slack from LP preparation, optimization, and recovery -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private theorem prepared_slack_word_length_bound (G : Instance) (x : Point G) (Z : Shore G) :
    let w := graphWord G ++ pointWord x ++ shoreWord Z
    (slackContextWord w (boxedSlackLPWord G x Z)).length ≤
      2 * w.length + 1 + slackLPWordLengthBound w.length := by
  intro w
  rw [slack_context_word_length]
  exact Nat.add_le_add_left (boxed_slack_lp_word_polynomial_bound G x Z) _

private theorem rat_word_sub_length (a b : ℚ) :
    (ratWord (a - b)).length ≤ 2 * ((ratWord a).length + (ratWord b).length) := by
  let z := a.num * (b.den : ℤ) - b.num * (a.den : ℤ)
  let d := a.den * b.den
  let k := a.num.natAbs.size + b.den.size + b.num.natAbs.size + a.den.size
  have hr : a - b = (z : ℚ) / (d : ℚ) := by
    rw [sub_eq_add_neg, Rat.add_def', Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, neg_mul,
      ← sub_eq_add_neg, Rat.mkRat_eq_div]
  obtain ⟨hd, hz⟩ := reduced_fraction_size _ z d (Nat.mul_pos a.pos b.pos) hr
  have hprod (x y : ℕ) (h : x.size + y.size ≤ k) : x * y ≤ 2 ^ k := by
    calc
      x * y ≤ 2 ^ x.size * 2 ^ y.size := Nat.mul_le_mul (Nat.lt_size_self x).le (Nat.lt_size_self y).le
      _ = 2 ^ (x.size + y.size) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h
  have hd' : d ≤ 2 ^ k := hprod a.den b.den (by dsimp only [k]; omega)
  have hz' : z.natAbs ≤ 2 ^ (k + 1) := by
    have h₁ := hprod a.num.natAbs b.den (by dsimp only [k]; omega)
    have h₂ := hprod b.num.natAbs a.den (by dsimp only [k]; omega)
    have hh := Int.natAbs_sub_le (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ))
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hh
    rw [pow_succ]
    dsimp only [z]
    omega
  have hden := Nat.size_le_size (hd.trans hd')
  have hnum := Nat.size_le_size (hz.trans hz')
  rw [Nat.size_pow] at hden hnum
  rw [rat_word_length, rat_word_length, rat_word_length]
  dsimp only [k] at hden hnum
  omega

private theorem len_rat_word_le_encoded_list (values : List ℚ) (r : ℚ) (h : r ∈ values) :
    (ratWord r).length ≤ (values.flatMap ratWord).length := by
  induction values with
  | nil => simp at h
  | cons q values ih =>
    simp only [List.mem_cons, List.flatMap_cons, List.length_append] at h ⊢
    rcases h with rfl | hv
    · exact Nat.le_add_right _ _
    · exact (ih hv).trans (Nat.le_add_left _ _)

private theorem slack_potential_from_list_word_length (G : Instance) (values : List ℚ)
    (h : values.length = (slackLPColumnOrder G).length) :
    ((List.ofFn (slackPotentialFromAssignment G (slackLPAssignmentFromList G values))).flatMap ratWord).length ≤
      G.n * (4 * (values.flatMap ratWord).length) := by
  let X := slackLPAssignmentFromList G values
  have hmem (a : SlackFlowColumn G) : X a ∈ values := by
    rw [← slack_lp_ordered_map_from_assignment G values h]
    exact List.mem_map_of_mem (slack_lp_column_order_complete G a)
  have hsize (a : SlackFlowColumn G) := len_rat_word_le_encoded_list values (X a) (hmem a)
  apply (list_flat_map_length_bound _ _ _ ?_).trans (by rw [List.length_ofFn])
  intro p hp
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
  change (ratWord (X (.inl (v, false)) - X (.inl (v, true)))).length ≤ _
  exact (rat_word_sub_length _ _).trans (by
    have h₁ := hsize (.inl (v, false))
    have h₂ := hsize (.inl (v, true))
    omega)

private theorem slack_report_length_on_wire (G : Instance) (x : Point G) (Z : Shore G)
    (values : List ℚ) (h : values.length = (slackLPColumnOrder G).length)
    (D : List (Shore G)) (hD : D.length ≤ G.n ^ 2) :
    let l := (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord)).length
    ((List.ofFn (slackPotentialFromAssignment G (slackLPAssignmentFromList G values))).flatMap ratWord ++
      shoreListWord D).length ≤ l ^ 3 + 6 * l ^ 2 + 1 := by
  intro l
  have hgraph : G.n ≤ (graphWord G).length := by
    simp only [graphWord, List.length_replicate, List.length_append]
    omega
  have hn : G.n ≤ l := by
    dsimp only [l]
    rw [slack_context_word_length, List.length_append, List.length_append]
    omega
  have hv : (values.flatMap ratWord).length ≤ l := by dsimp only [l]; rw [slack_context_word_length]; omega
  have hpotential := (slack_potential_from_list_word_length G values h).trans (Nat.mul_le_mul hn
    (Nat.mul_le_mul_left _ hv))
  have hshores : (shoreListWord D).length ≤ l ^ 2 * (l + 2) + 1 := by
    have hn₂ : D.length ≤ l ^ 2 := hD.trans (Nat.pow_le_pow_left hn _)
    have hsize : D.length.size ≤ D.length := Nat.size_le.mpr Nat.lt_two_pow_self
    calc
      _ = 2 * D.length.size + 1 + D.length * G.n := shore_list_word_length G D
      _ ≤ 2 * D.length + 1 + D.length * G.n := by omega
      _ = D.length * (G.n + 2) + 1 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul hn₂ (Nat.add_le_add_right hn _)) _
  rw [List.length_append]
  calc
    _ ≤ l * (4 * l) + (l ^ 2 * (l + 2) + 1) := Nat.add_le_add hpotential hshores
    _ = _ := by ring

/-- On valid optimum vectors, all certificate words are bounded by a
fixed polynomial in the framed input length. -/
private theorem slack_certificate_output_bound (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (values : List ℚ) (report : Word)
    (hf : ListedLPFeasible (listedBoxedSlackLP G x Z) values)
    (ho : ∀ other : List ℚ, ListedLPFeasible (listedBoxedSlackLP G x Z) other →
      listedDot (listedBoxedSlackLP G x Z).1 other ≤ listedDot (listedBoxedSlackLP G x Z).1 values)
    (hreport : slackCertificateFromLPWord G x Z (values.flatMap ratWord) = some report) :
    let l := (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord)).length
    report.length ≤ l ^ 3 + 6 * l ^ 2 + 1 := by
  let D := slackFamilyFromLPAssignment G x Z (slackLPAssignmentFromList G values)
  obtain ⟨hN, _, _, _, _, _, hcard, hc⟩ := least_slack_from_ordered_lp_optimum G x hx Z values hf ho
  rw [hc] at hreport
  have he := Option.some.inj hreport
  have hD : D.length ≤ G.n ^ 2 := by
    change D.toFinset.card ≤ _ at hcard
    rw [List.toFinset_card_of_nodup hN] at hcard
    have hn (S : Shore G) : S.card ≤ G.n := (card_le_univ S).trans_eq (Fintype.card_fin G.n)
    exact hcard.trans (by rw [pow_two]; exact Nat.mul_le_mul (hn Z) (hn (univ \ Z)))
  rw [← he]
  exact slack_report_length_on_wire G x Z values (hf.1.trans (List.length_map _)) D hD

/-- Prepare the LP and retain the original graph and shore through optimization
so both the optimizer and certificate recovery can use them. -/
private theorem least_slack_from_machine_stages (prepare solve finish : PolyMachine)
    (valid : (G : Instance) → List ℚ → Prop)
    (hprepare : ∀ (G : Instance) (x : Point G) (Z : Shore G), G.BaseFeasible x →
      prepare.computes (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
    (hsolve : ∀ (G : Instance) (x : Point G) (Z : Shore G), G.BaseFeasible x →
      let lp := listedBoxedSlackLP G x Z
      ∃ values : List ℚ,
        ListedLPFeasible lp values ∧
        (∀ other, ListedLPFeasible lp other → listedDot lp.1 other ≤ listedDot lp.1 values) ∧
        valid G values ∧
        solve.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (boxedSlackLPWord G x Z))
          (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord)))
    (hfinish : ∀ (G : Instance) (x : Point G) (Z : Shore G) (values : List ℚ) (report : Word),
      values.length = (slackLPColumnOrder G).length → valid G values →
      slackCertificateFromLPWord G x Z (values.flatMap ratWord) = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) (values.flatMap ratWord)) report) :
    ∃ machine : PolyMachine, ∀ (G : Instance) (x : Point G), G.BaseFeasible x →
      ∀ U : Shore G, ∃ (p : Fin G.n → ℚ) (D : List (Shore G)),
        D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset U ∧
        G.slackPotential x p ∧ (∑ v ∈ U, p v) = G.leastSlack x U ∧
        G.familySlack x D.toFinset = G.leastSlack x U ∧
        machine.computes (graphWord G ++ pointWord x ++ shoreWord (G := G) U)
          ((List.ofFn p).flatMap ratWord ++ shoreListWord (G := G) D) := by
  let prepareFramed := framePolyMachine prepare false
  refine ⟨composePolyMachines (composePolyMachines prepareFramed solve) finish, ?_⟩
  intro G x hx Z
  obtain ⟨values, hFeas, hOpt, hValid, hSolves⟩ := hsolve G x Z hx
  obtain ⟨hN, ha, hpar, hp, hval, hF, _, hWord⟩ := least_slack_from_ordered_lp_optimum G x hx Z values hFeas hOpt
  refine ⟨_, _, hN, ha, hpar, hp, hval, hF, ?_⟩
  let w := graphWord G ++ pointWord x ++ shoreWord Z
  have hMatrix := frame_machine_retains_input prepare w (boxedSlackLPWord G x Z) (hprepare G x Z hx)
  exact compose_poly_machines_computes _ _ _ _ _
    (compose_poly_machines_computes _ _ _ _ _ hMatrix hSolves)
    (hfinish G x Z values _ (hFeas.1.trans (List.length_map _)) hValid hWord)

end BoundedWeights.ExactLP
