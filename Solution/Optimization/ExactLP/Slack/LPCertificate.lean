module

public import Solution.Optimization.ExactLP.Slack.FlowLP
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Slack.FlowLP

/-! # LP column order, rational encoding, and optimum certificates -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

private def listCartesian {A B : Type*} (as : List A) (bs : List B) : List (A × B) :=
  as.flatMap fun a => bs.map (fun b => (a, b))

private theorem mem_list_cartesian {A B : Type*} (as : List A) (bs : List B)
    (a : A) (b : B) (ha : a ∈ as) (hb : b ∈ bs) : (a, b) ∈ listCartesian as bs :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hb⟩

private def slackFlowArcOrder (G : Instance) : List (SlackNetworkArc G) :=
  ((slackResidualArcOrder G).map Prod.fst).dedup

private theorem mem_slack_flow_arc_order (G : Instance) (a : SlackNetworkArc G) :
    a ∈ slackFlowArcOrder G :=
  List.mem_dedup.mpr (List.mem_map_of_mem (slack_residual_arc_order_complete G (a, false)))

private def slackLPColumnOrder (G : Instance) : List (SlackFlowColumn G) :=
  ((listBothOrientations (List.finRange G.n)).map Sum.inl ++
    (listCartesian (listCartesian (List.finRange G.n) (List.finRange G.n)) (slackFlowArcOrder G)).map
      Sum.inr).dedup

private theorem slack_lp_column_order_complete (G : Instance) (a : SlackFlowColumn G) :
    a ∈ slackLPColumnOrder G := by
  apply List.mem_dedup.mpr
  rcases a with ⟨v, b⟩ | ⟨⟨z, s⟩, a⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem
      (mem_list_both_orientations _ v b (List.mem_finRange v)))
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (mem_list_cartesian _ _ _ _ (mem_list_cartesian _ _ z s (List.mem_finRange z) (List.mem_finRange s))
        (mem_slack_flow_arc_order G a)))

private theorem slack_lp_column_order_nodup (G : Instance) : (slackLPColumnOrder G).Nodup :=
  List.nodup_dedup _

private def slackLPPairOrder (G : Instance) : List (SlackFlowPair G) :=
  (listCartesian (List.finRange G.n) (List.finRange G.n)).filterMap fun p =>
    if h : p.2 ≠ p.1 then some ⟨p, h⟩ else none

private theorem slack_lp_pair_order_complete (G : Instance) (p : SlackFlowPair G) :
    p ∈ slackLPPairOrder G := by
  apply List.mem_filterMap.mpr
  exact ⟨p.val, mem_list_cartesian _ _ p.val.1 p.val.2 (List.mem_finRange _) (List.mem_finRange _),
    by rw [dite_eq_left p.property]⟩

private def slackLPRowOrder (G : Instance) : List (BoxedSlackRow G) :=
  let vertices := listBothOrientations (List.finRange G.n)
  let arcs := listBothOrientations (slackFlowArcOrder G)
  let balance := [false, true]
  let blocks := (slackLPPairOrder G).flatMap fun p =>
    (arcs.map (fun a => (p, Sum.inl a))) ++
    (vertices.map (fun v => (p, Sum.inr (Sum.inl v)))) ++ [(p, Sum.inr (Sum.inr ()))]
  let base : List (SlackFlowRow G) :=
    vertices.map Sum.inl ++ balance.map (fun b => .inr (.inl b)) ++ blocks.map (fun p => .inr (.inr p))
  base.map Sum.inl ++ (listBothOrientations (slackLPColumnOrder G)).map Sum.inr

private theorem slack_lp_row_order_complete (G : Instance) (r : BoxedSlackRow G) :
    r ∈ slackLPRowOrder G := by
  unfold slackLPRowOrder
  dsimp only
  rcases r with r | ⟨c, b⟩
  · apply List.mem_append_left
    apply List.mem_map_of_mem
    rcases r with ⟨v, b⟩ | (b | ⟨p, row⟩)
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (mem_list_both_orientations _ v b (List.mem_finRange v))))
    · apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_map_of_mem
      cases b <;> simp
    · apply List.mem_append_right
      apply List.mem_map_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨p, slack_lp_pair_order_complete G p, ?_⟩
      rcases row with ⟨a, b⟩ | (⟨v, b⟩ | u)
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (mem_list_both_orientations _ a b (mem_slack_flow_arc_order G a))))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (mem_list_both_orientations _ v b (List.mem_finRange v))))
      · cases u
        exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (mem_list_both_orientations _ c b (slack_lp_column_order_complete G c)))

private def boxedSlackLPWord (G : Instance) (x : Point G) (Z : Shore G) : Word :=
  let columns := slackLPColumnOrder G
  let rows := slackLPRowOrder G
  natWord columns.length ++ natWord rows.length ++
    (columns.flatMap fun a => ratWord (slackLPObjectiveVector G Z a)) ++
    (rows.flatMap fun r => ratWord (boxedSlackLPRhs G x r) ++
      (columns.flatMap fun a => ratWord (boxedSlackLPMatrix G x r a)))

private def readEdgeWord (w : Word) : Option ((ℕ × ℕ) × Word) :=
  (readNatWord w).bind fun (a, rest) =>
    (readNatWord rest).map fun (b, tail) => ((a, b), tail)

private def encodeEdgeWord (p : ℕ × ℕ) : Word := natWord p.1 ++ natWord p.2

private theorem read_edge_word_prefix (p : ℕ × ℕ) (rest : Word) :
    readEdgeWord (encodeEdgeWord p ++ rest) = some (p, rest) := by
  rcases p with ⟨a, b⟩
  simp only [encodeEdgeWord, readEdgeWord, List.append_assoc, read_nat_word_prefix,
    Option.bind_some, Option.map_some]

private structure SlackGraphData where
  vertices : ℕ
  freeEdges : List (ℕ × ℕ)
  candidateEdges : List (ℕ × ℕ)

private def slackGraphData (G : Instance) : SlackGraphData where
  vertices := G.n
  freeEdges := List.ofFn fun e => ((G.free e).1.val, (G.free e).2.val)
  candidateEdges := List.ofFn fun e => ((G.link e).1.val, (G.link e).2.val)

private def readSlackGraph (w : Word) : Option (SlackGraphData × Word) :=
  (readUnaryLength w).bind fun (n, rest) =>
    (readNatWord rest).bind fun (f, rest) =>
      (readNatWord rest).bind fun (m, rest) =>
        (readWordList readEdgeWord f rest).bind fun (free, rest) =>
          (readWordList readEdgeWord m rest).map fun (paid, tail) => (⟨n, free, paid⟩, tail)

private theorem read_graph_word_prefix (G : Instance) (rest : Word) :
    readSlackGraph (graphWord G ++ rest) = some (slackGraphData G, rest) := by
  let data := slackGraphData G
  have hl : (data.freeEdges).length = G.f := List.length_ofFn
  have hr : (data.candidateEdges).length = G.m := List.length_ofFn
  have hf := read_word_list_prefix readEdgeWord encodeEdgeWord read_edge_word_prefix data.freeEdges
  have hm := read_word_list_prefix readEdgeWord encodeEdgeWord read_edge_word_prefix data.candidateEdges
  rw [hl] at hf
  rw [hr] at hm
  let encode (p : Fin G.n × Fin G.n) := natWord p.1.val ++ natWord p.2.val
  change readSlackGraph ((List.replicate G.n true ++ [false] ++ natWord G.f ++ natWord G.m ++
    (List.ofFn G.free).flatMap encode ++ (List.ofFn G.link).flatMap encode) ++ rest) = _
  have hf' : (List.ofFn G.free).flatMap encode = data.freeEdges.flatMap encodeEdgeWord := by
    change _ = (List.ofFn ((fun p : Fin G.n × Fin G.n => (p.1.val, p.2.val)) ∘ G.free)).flatMap encodeEdgeWord
    rw [← List.map_ofFn, List.flatMap_map]
    rfl
  have hm' : (List.ofFn G.link).flatMap encode = data.candidateEdges.flatMap encodeEdgeWord := by
    change _ = (List.ofFn ((fun p : Fin G.n × Fin G.n => (p.1.val, p.2.val)) ∘ G.link)).flatMap encodeEdgeWord
    rw [← List.map_ofFn, List.flatMap_map]
    rfl
  simp only [hf', hm', readSlackGraph, List.append_assoc, List.cons_append, List.nil_append,
    read_unary_length_prefix, Option.bind_some, read_nat_word_prefix, hf, hm, Option.map_some]
  rfl

private def readSlackInput (w : Word) : Option ((SlackGraphData × List ℚ × Word) × Word) :=
  (readSlackGraph w).bind fun (graph, rest) =>
    (readWordList readRatWord graph.candidateEdges.length rest).bind fun (point, rest) =>
      (readFixedBits graph.vertices rest).map fun (shore, tail) => ((graph, point, shore), tail)

private theorem read_slack_input_prefix (G : Instance) (x : Point G) (Z : Shore G) (rest : Word) :
    readSlackInput ((graphWord G ++ pointWord x ++ shoreWord Z) ++ rest) =
      some ((slackGraphData G, List.ofFn x, shoreWord Z), rest) := by
  have hpoint := read_word_list_prefix readRatWord ratWord read_rat_word_prefix (List.ofFn x)
    (shoreWord Z ++ rest)
  have hshore := read_fixed_bits_prefix (shoreWord Z) rest
  rw [show (shoreWord Z).length = G.n from List.length_ofFn] at hshore
  simp only [List.append_assoc, readSlackInput, read_graph_word_prefix, Option.bind_some,
    slackGraphData, List.length_ofFn, pointWord] at hpoint ⊢
  simp only [hpoint, Option.bind_some, hshore, Option.map_some]

private theorem complete_nodup_order_length {A : Type*} [Fintype A] [DecidableEq A]
    (xs : List A) (hN : xs.Nodup) (hall : ∀ a, a ∈ xs) : xs.length = Fintype.card A := by
  have he : xs.toFinset = univ := by ext a; simpa using hall a
  have h := congrArg Finset.card he
  simpa only [List.toFinset_card_of_nodup hN, card_univ] using h

private theorem list_cartesian_length {A B : Type*} (xs : List A) (ys : List B) :
    (listCartesian xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [listCartesian]
  | cons a xs ih =>
    simp only [listCartesian, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem list_both_orientations_length {A : Type*} (xs : List A) :
    (listBothOrientations xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [listBothOrientations, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    rw [ih]
    omega

private theorem slack_lp_pair_order_length_le (G : Instance) :
    (slackLPPairOrder G).length ≤ G.n ^ 2 := by
  unfold slackLPPairOrder
  refine (List.length_filterMap_le _ _).trans_eq ?_
  simp only [list_cartesian_length, List.length_finRange, pow_two]

private theorem ordered_slack_lp_dimensions (G : Instance) :
    let n := G.n
    let e := 2 * (G.f + G.m + n)
    (slackLPColumnOrder G).length = 2 * n + n ^ 2 * e ∧
      (slackLPRowOrder G).length ≤ 2 * n + 2 + n ^ 2 * (2 * e + 2 * n + 1) +
        2 * (slackLPColumnOrder G).length := by
  intro n e
  have hcols := (complete_nodup_order_length _ (slack_lp_column_order_nodup G)
    (slack_lp_column_order_complete G)).trans (slack_lp_dimensions G).1
  have harcs : (slackFlowArcOrder G).length = e := by
    have hnd : (slackFlowArcOrder G).Nodup := List.nodup_dedup _
    rw [complete_nodup_order_length _ hnd (mem_slack_flow_arc_order G)]
    dsimp only [SlackNetworkArc, Arc, Edge, e, n]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  refine ⟨hcols, ?_⟩
  simp only [slackLPRowOrder, List.length_append, List.length_map, list_both_orientations_length,
    List.length_finRange, List.length_cons, List.length_nil]
  let block (p : SlackFlowPair G) :
      List (SlackFlowPair G × ((SlackNetworkArc G × Bool) ⊕ ((Fin G.n × Bool) ⊕ Unit))) :=
    ((listBothOrientations (slackFlowArcOrder G)).map fun a => (p, .inl a)) ++
    ((listBothOrientations (List.finRange G.n)).map fun v => (p, .inr (.inl v))) ++ [(p, .inr (.inr ()))]
  have hblock := list_flat_map_length_bound (slackLPPairOrder G) block
    (2 * e + 2 * n + 1) (fun p _ => by
      simp only [block, List.length_append, List.length_map, List.length_cons, List.length_nil,
        list_both_orientations_length, List.length_finRange, harcs, n, Nat.zero_add, le_rfl])
  have hp := Nat.mul_le_mul_right (2 * e + 2 * n + 1) (slack_lp_pair_order_length_le G)
  have hb := hblock.trans hp
  change 2 * n + (0 + 1 + 1) + ((slackLPPairOrder G).flatMap block).length +
    2 * (slackLPColumnOrder G).length ≤ _
  dsimp only [n] at hb ⊢
  omega

private theorem enough_bits_for_graph_sizes (G : Instance) :
    G.n ≤ (graphWord G).length ∧ G.f ≤ (graphWord G).length ∧ G.m ≤ (graphWord G).length := by
  let encode (p : Fin G.n × Fin G.n) := natWord p.1.val ++ natWord p.2.val
  have hlen (T : List (Fin G.n × Fin G.n)) : T.length ≤ (T.flatMap encode).length := by
    induction T with
    | nil => simp
    | cons p T ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have h : 1 ≤ (encode p).length := by
        simp only [encode, List.length_append, nat_word_length]
        omega
      omega
  have hf := hlen (List.ofFn G.free)
  have hm := hlen (List.ofFn G.link)
  simp only [List.length_ofFn] at hf hm
  change _ ≤ (List.replicate G.n true ++ [false] ++ natWord G.f ++ natWord G.m ++
    (List.ofFn G.free).flatMap encode ++ (List.ofFn G.link).flatMap encode).length ∧ _ ∧ _
  simp only [graphWord, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, encode] at hf hm ⊢
  omega

private def slackLPWordLengthBound (l : ℕ) : ℕ :=
  let columns := 2 * l + l ^ 2 * (6 * l)
  let rows := 2 * l + 2 + l ^ 2 * (14 * l + 1) + 2 * columns
  2 * columns + 1 + (2 * rows + 1) + columns * 9 + rows * (5 * l + 11 + columns * 9)

private theorem boxed_slack_lp_word_polynomial_bound (G : Instance) (x : Point G) (Z : Shore G) :
    (boxedSlackLPWord G x Z).length ≤
      slackLPWordLengthBound ((graphWord G ++ pointWord x ++ shoreWord Z).length) := by
  let L := (graphWord G ++ pointWord x ++ shoreWord Z).length
  let nCols := 2 * L + L ^ 2 * (6 * L)
  let nRows := 2 * L + 2 + L ^ 2 * (14 * L + 1) + 2 * nCols
  let columns := slackLPColumnOrder G
  let rows := slackLPRowOrder G
  have hg : (graphWord G).length ≤ L := by simp only [L, List.length_append]; omega
  have hx : (pointWord x).length ≤ L := by simp only [L, List.length_append]; omega
  obtain ⟨hn, hf, hm⟩ := enough_bits_for_graph_sizes G
  have hN := hn.trans hg
  have hF := hf.trans hg
  have hM := hm.trans hg
  have hE : 2 * (G.f + G.m + G.n) ≤ 6 * L := by omega
  obtain ⟨hColCount, hRowCount⟩ := ordered_slack_lp_dimensions G
  have hC : columns.length ≤ nCols := by
    change (slackLPColumnOrder G).length ≤ 2 * L + L ^ 2 * (6 * L)
    rw [hColCount]
    gcongr
  have hR : rows.length ≤ nRows := by
    apply hRowCount.trans
    dsimp only [nRows]
    have hW : 2 * (2 * (G.f + G.m + G.n)) + 2 * G.n + 1 ≤ 14 * L + 1 := by omega
    gcongr
  have hsize (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hhead (n m : ℕ) (h : n ≤ m) : (natWord n).length ≤ 2 * m + 1 := by
    rw [nat_word_length]
    have hh := (hsize n).trans h
    omega
  have hobj : (columns.flatMap fun a => ratWord (slackLPObjectiveVector G Z a)).length ≤ nCols * 9 :=
    (list_flat_map_length_bound _ _ _ (fun a _ => slack_lp_objective_entries_short G Z a)).trans
      (Nat.mul_le_mul_right 9 hC)
  have hb (r : BoxedSlackRow G) : (ratWord (boxedSlackLPRhs G x r)).length ≤ 5 * L + 11 := by
    have h := boxed_slack_lp_rhs_short G x r
    have hs := hsize (G.f + G.m + 1)
    omega
  have hc (r : BoxedSlackRow G) :
      (columns.flatMap fun a => ratWord (boxedSlackLPMatrix G x r a)).length ≤ nCols * 9 :=
    (list_flat_map_length_bound _ _ _ (fun a _ => boxed_slack_lp_matrix_entries_short G x r a)).trans
      (Nat.mul_le_mul_right 9 hC)
  have hr : (rows.flatMap fun r => ratWord (boxedSlackLPRhs G x r) ++
      columns.flatMap fun a => ratWord (boxedSlackLPMatrix G x r a)).length ≤
        nRows * (5 * L + 11 + nCols * 9) :=
    (list_flat_map_length_bound _ _ _ (fun r _ => by
      rw [List.length_append]; exact Nat.add_le_add (hb r) (hc r))).trans (Nat.mul_le_mul_right _ hR)
  change (natWord columns.length ++ natWord rows.length ++
    (columns.flatMap fun a => ratWord (slackLPObjectiveVector G Z a)) ++
    (rows.flatMap fun r => ratWord (boxedSlackLPRhs G x r) ++
      columns.flatMap fun a => ratWord (boxedSlackLPMatrix G x r a))).length ≤
      2 * nCols + 1 + (2 * nRows + 1) + nCols * 9 + nRows * (5 * L + 11 + nCols * 9)
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hhead _ _ hC) (hhead _ _ hR)) hobj) hr

private abbrev ListedRationalLP := List ℚ × List (ℚ × List ℚ)

private def listedBoxedSlackLP (G : Instance) (x : Point G) (Z : Shore G) : ListedRationalLP :=
  let cols := slackLPColumnOrder G
  (cols.map (slackLPObjectiveVector G Z),
    (slackLPRowOrder G).map fun r => (boxedSlackLPRhs G x r, cols.map (boxedSlackLPMatrix G x r)))

private def encodeListedLPRow (r : ℚ × List ℚ) : Word := ratWord r.1 ++ r.2.flatMap ratWord

private def readListedLPRow (width : ℕ) (w : Word) : Option ((ℚ × List ℚ) × Word) :=
  (readRatWord w).bind fun (rhs, rest) =>
    (readWordList readRatWord width rest).map fun (row, tail) => ((rhs, row), tail)

private theorem read_listed_lp_row_prefix (r : ℚ × List ℚ) (rest : Word) :
    readListedLPRow r.2.length (encodeListedLPRow r ++ rest) = some (r, rest) := by
  rcases r with ⟨b, xs⟩
  simp only [encodeListedLPRow, readListedLPRow, List.append_assoc, read_rat_word_prefix, Option.bind_some,
    read_word_list_prefix readRatWord ratWord read_rat_word_prefix, Option.map_some]

private def readListedLP (w : Word) : Option (ListedRationalLP × Word) :=
  (readNatWord w).bind fun (n, rest) =>
    (readNatWord rest).bind fun (m, rest) =>
      (readWordList readRatWord n rest).bind fun (obj, rest) =>
        (readWordList (readListedLPRow n) m rest).map fun (rows, tail) => ((obj, rows), tail)

private theorem constant_width_lp_rows_prefix (n : ℕ) (rows : List (ℚ × List ℚ))
    (hwidth : ∀ r ∈ rows, r.2.length = n) (rest : Word) :
    readWordList (readListedLPRow n) rows.length (rows.flatMap encodeListedLPRow ++ rest) =
      some (rows, rest) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have hr := hwidth r List.mem_cons_self
    have h := read_listed_lp_row_prefix r (rows.flatMap encodeListedLPRow ++ rest)
    rw [hr] at h
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, readWordList,
      h, Option.bind_some, ih (fun r hr => hwidth r (List.mem_cons_of_mem _ hr)), Option.map_some]

private theorem read_boxed_slack_lp_prefix (G : Instance) (x : Point G) (Z : Shore G) (rest : Word) :
    readListedLP (boxedSlackLPWord G x Z ++ rest) = some (listedBoxedSlackLP G x Z, rest) := by
  let cols := slackLPColumnOrder G
  let rows := slackLPRowOrder G
  let lp := listedBoxedSlackLP G x Z
  have ho : lp.1.length = cols.length := List.length_map _
  have hr : lp.2.length = rows.length := List.length_map _
  have hw : ∀ r ∈ lp.2, r.2.length = cols.length := by
    intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact List.length_map _
  have enc : boxedSlackLPWord G x Z = natWord cols.length ++ natWord rows.length ++
      lp.1.flatMap ratWord ++ lp.2.flatMap encodeListedLPRow := by
    simp [boxedSlackLPWord, listedBoxedSlackLP, lp, cols, rows, List.flatMap_map, encodeListedLPRow]
  have hobj := read_word_list_prefix readRatWord ratWord read_rat_word_prefix lp.1
    (lp.2.flatMap encodeListedLPRow ++ rest)
  rw [ho] at hobj
  have hrows := constant_width_lp_rows_prefix cols.length lp.2 hw rest
  rw [hr] at hrows
  rw [enc]
  simp only [readListedLP, List.append_assoc, read_nat_word_prefix, Option.bind_some,
    hobj, hrows, Option.map_some, Prod.eta]
  rfl

private def slackLPAssignmentFromList (G : Instance) (values : List ℚ) (a : SlackFlowColumn G) : ℚ :=
  values[(slackLPColumnOrder G).idxOf a]?.getD 0

private theorem slack_lp_assignment_from_ordered_map (G : Instance) (X : SlackFlowColumn G → ℚ) :
    slackLPAssignmentFromList G ((slackLPColumnOrder G).map X) = X := by
  funext a
  have h := List.idxOf_lt_length_of_mem (slack_lp_column_order_complete G a)
  simp only [slackLPAssignmentFromList, List.getElem?_map, List.getElem?_eq_getElem h,
    List.getElem_idxOf h, Option.map_some, Option.getD_some]

private theorem slack_lp_ordered_map_from_assignment (G : Instance) (values : List ℚ)
    (h : values.length = (slackLPColumnOrder G).length) :
    (slackLPColumnOrder G).map (slackLPAssignmentFromList G values) = values := by
  apply List.ext_getElem (by simp only [List.length_map, h])
  intro i hi h'i
  have hi' : i < (slackLPColumnOrder G).length := by simpa only [List.length_map] using hi
  simp only [List.getElem_map, slackLPAssignmentFromList,
    (slack_lp_column_order_nodup G).idxOf_getElem i hi', List.getElem?_eq_getElem h'i, Option.getD_some]

private def readSlackLPAssignment (G : Instance) (w : Word) : Option ((SlackFlowColumn G → ℚ) × Word) :=
  (readWordList readRatWord (slackLPColumnOrder G).length w).map fun (values, rest) =>
    (slackLPAssignmentFromList G values, rest)

private theorem read_slack_lp_assignment_prefix (G : Instance) (values : List ℚ)
    (h : values.length = (slackLPColumnOrder G).length) (rest : Word) :
    readSlackLPAssignment G (values.flatMap ratWord ++ rest) =
      some (slackLPAssignmentFromList G values, rest) := by
  unfold readSlackLPAssignment
  rw [← h, read_word_list_prefix readRatWord ratWord read_rat_word_prefix]
  rfl

private def listedDot (a b : List ℚ) : ℚ := (List.zipWith (· * ·) a b).sum

private theorem listed_dot_in_column_order (G : Instance) (a b : SlackFlowColumn G → ℚ) :
    listedDot ((slackLPColumnOrder G).map a) ((slackLPColumnOrder G).map b) = ∑ j, a j * b j := by
  let cols := slackLPColumnOrder G
  have h (l : List (SlackFlowColumn G)) :
      listedDot (l.map a) (l.map b) = (l.map fun j => a j * b j).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [listedDot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih]
  change listedDot (cols.map a) (cols.map b) = _
  rw [h]
  have he : cols.toFinset = univ := by
    ext j
    simpa only [List.mem_toFinset, mem_univ, iff_true] using slack_lp_column_order_complete G j
  rw [← he]
  change (cols.map fun j => a j * b j).sum = (cols.toFinset.val.map fun j => a j * b j).sum
  rw [List.toFinset_val, List.dedup_eq_self.mpr (slack_lp_column_order_nodup G)]
  rfl

private def ListedLPFeasible (lp : ListedRationalLP) (values : List ℚ) : Prop :=
  values.length = lp.1.length ∧ ∀ r ∈ lp.2, r.1 ≤ listedDot r.2 values

private theorem listed_lp_feasibility_matches (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) :
    ListedLPFeasible (listedBoxedSlackLP G x Z) ((slackLPColumnOrder G).map X) ↔
      ∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * X a := by
  constructor
  · intro h r
    have hr : (boxedSlackLPRhs G x r, (slackLPColumnOrder G).map (boxedSlackLPMatrix G x r)) ∈
        (listedBoxedSlackLP G x Z).2 := List.mem_map_of_mem (slack_lp_row_order_complete G r)
    have hh := h.2 _ hr
    rw [listed_dot_in_column_order] at hh
    exact hh
  · intro h
    refine ⟨by simp only [listedBoxedSlackLP, List.length_map], fun r hr => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    change boxedSlackLPRhs G x i ≤ listedDot _ _
    rw [listed_dot_in_column_order]
    exact h i

private def slackPotentialFromAssignment (G : Instance) (X : SlackFlowColumn G → ℚ) (v : Fin G.n) : ℚ :=
  X (.inl (v, false)) - X (.inl (v, true))

private def slackLPFlowShore (G : Instance) (x : Point G) (X : SlackFlowColumn G → ℚ)
    (z s : Fin G.n) : Shore G :=
  leastResidualShore (slackNetworkTail G s) (slackNetworkHead G z)
    (splitSlackNetworkCapacity G x (fun v => X (.inl (v, false))) (fun v => X (.inl (v, true))) s)
    (fun a => X (.inr ((z, s), a))) z

private def slackFamilyFromLPAssignment (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) : List (Shore G) :=
  recoverSlackCutFamily Z (slackLPFlowShore G x X)

/-- A tight pair cut is already a dual certificate for the corresponding
flow inside the LP solution. Its required value equals the cut capacity. -/
private theorem split_slack_flow_least_tight_shore (G : Instance) (x : Point G)
    (pPlus pMinus : Fin G.n → ℚ) (f : Fin G.n → Fin G.n → SlackNetworkArc G → ℚ)
    (hF : SlackFlowLPFeasible G x pPlus pMinus f)
    (hp : G.slackPotential x (fun v => pPlus v - pMinus v)) (Z : Shore G)
    (hOpt : ∀ q, G.slackPotential x q → (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, (pPlus v - pMinus v))
    (z s : Fin G.n) (hz : z ∈ Z) (hs : s ∉ Z) :
    IsLeastSeparatingShore (slackTightShores G x (fun v => pPlus v - pMinus v)) z s
      (leastResidualShore (slackNetworkTail G s) (slackNetworkHead G z)
        (splitSlackNetworkCapacity G x pPlus pMinus s) (f z s) z) := by
  let tail := slackNetworkTail G s
  let head := slackNetworkHead G z
  let c := splitSlackNetworkCapacity G x pPlus pMinus s
  let p : Fin G.n → ℚ := fun v => pPlus v - pMinus v
  let offset : ℚ := 2 + ∑ v, pPlus v
  let M := leastResidualShore tail head c (f z s) z
  have hne : s ≠ z := fun he => hs (he ▸ hz)
  obtain ⟨W, hWTight, hzW, hsW⟩ := optimal_slack_has_tight_pairs G x p hp Z hOpt z hz s hs
  obtain ⟨hf, hval⟩ := hF.2.2 z s hne
  change FeasibleArcFlow tail head c (f z s) s z at hf
  change offset ≤ flowDivergence tail head (f z s) s at hval
  have htight (U : Shore G) (hu : U ∈ slackTightShores G x p) (hzU : z ∈ U) (hsU : s ∉ U) :
      directedCutValue tail head c U = offset := by
    rw [split_slack_network_cut_value G x pPlus pMinus z s U hzU hsU]
    have he := (mem_filter.mp hu).2
    change (∑ v ∈ U, p v) = G.cutSlack x U at he
    change G.cutSlack x U - (∑ v ∈ U, p v) + offset = offset
    rw [he, sub_self, zero_add]
  have hW := htight W hWTight hzW hsW
  have hbest (g : SlackNetworkArc G → ℚ) (hg : FeasibleArcFlow tail head c g s z) :
      flowDivergence tail head g s ≤ flowDivergence tail head (f z s) s :=
    (flow_value_le_cut tail head c g s z hg W hzW hsW).trans (hW.trans_le hval)
  obtain ⟨hzM, hsM, hmin⟩ := least_residual_shore_of_optimal_flow tail head c (f z s) s z hne hf hbest
  have hfM := flow_value_le_cut tail head c (f z s) s z hf M hzM hsM
  have hM : directedCutValue tail head c M = offset :=
    le_antisymm ((hmin W hzW hsW).1.trans_eq hW) (hval.trans hfM)
  have hcut := split_slack_network_cut_value G x pPlus pMinus z s M hzM hsM
  change directedCutValue tail head c M = G.cutSlack x M - (∑ v ∈ M, p v) + offset at hcut
  rw [hM] at hcut
  have hMTight : M ∈ slackTightShores G x p :=
    mem_filter.mpr ⟨mem_univ _, by linarith only [hcut]⟩
  exact ⟨hMTight, hzM, hsM, fun U hu hzU hsU =>
    (hmin U hzU hsU).2 ((htight U hu hzU hsU).trans hM.symm)⟩

/-- Read the attaining family from the flow columns of the boxed LP
optimum by reverse reachability. No new flow computation is needed. -/
private theorem least_slack_from_boxed_lp_flow_columns (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (X : SlackFlowColumn G → ℚ)
    (hX : ∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * X a)
    (hOpt : ∀ Y : SlackFlowColumn G → ℚ,
      (∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * Y a) →
      (∑ a, slackLPObjectiveVector G Z a * Y a) ≤ ∑ a, slackLPObjectiveVector G Z a * X a) :
    let p := slackPotentialFromAssignment G X
    let D := slackFamilyFromLPAssignment G x Z X
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.slackPotential x p ∧ (∑ v ∈ Z, p v) = G.leastSlack x Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card := by
  obtain ⟨pPlus, pMinus, f, rfl⟩ := unpack_slack_lp_point G X
  let X := packSlackLPPoint G pPlus pMinus f
  intro p D
  have hRows := ((boxed_slack_lp_rows_exact G x X).mp hX).1
  have hF : SlackFlowLPFeasible G x pPlus pMinus f := (slack_lp_rows_exact G x pPlus pMinus f).mp (fun r =>
    (linear_form_dot_product (slackLPRow G x r).1 X).symm ▸ hRows r)
  have hp : G.slackPotential x (fun v => pPlus v - pMinus v) :=
    (slack_flow_lp_projection G x hx pPlus pMinus hF.1).mpr ⟨f, hF⟩
  have hOptP (q : Fin G.n → ℚ) (hq : G.slackPotential x q) :
      (∑ v ∈ Z, q v) ≤ ∑ v ∈ Z, (pPlus v - pMinus v) := by
    obtain ⟨Y, hY, hBox, he⟩ := slack_matrix_feasible_box_lift G x hx q hq
    have hh := hOpt Y ((boxed_slack_lp_rows_exact G x Y).mpr ⟨hY, hBox⟩)
    rw [slack_lp_dot_objective_eq, slack_lp_dot_objective_eq] at hh
    simpa only [he, packSlackLPPoint, Bool.false_eq_true, ite_true, ite_false] using hh
  have hval : (∑ v ∈ Z, (pPlus v - pMinus v)) = G.leastSlack x Z := by
    obtain ⟨_, _, ⟨q, hq, he⟩, hbound⟩ := leastSlack_min_max G x hx Z
    exact le_antisymm (hbound _ hp) (he.symm.trans_le (hOptP q hq))
  have hM (z : Fin G.n) (hz : z ∈ Z) (s : Fin G.n) (hs : s ∉ Z) :
      IsLeastSeparatingShore (slackTightShores G x (fun v => pPlus v - pMinus v)) z s
        (slackLPFlowShore G x X z s) := by
    simpa only [slackLPFlowShore, X, packSlackLPPoint, Bool.false_eq_true, ite_true, ite_false] using
      split_slack_flow_least_tight_shore G x pPlus pMinus f hF hp Z hOptP z s hz hs
  obtain ⟨hn, hc, ha, hpar, hAttain, _⟩ := recovered_slack_family_attains G x hx _ hp Z
    (slackLPFlowShore G x X) hM
  exact ⟨hn, ha, hpar, hp, hval, hAttain.trans hval, hc⟩

private def slackCertificateFromLPWord (G : Instance) (x : Point G) (Z : Shore G) (w : Word) : Option Word :=
  (readSlackLPAssignment G w).bind fun (X, tail) =>
    if tail = [] then
      let p := slackPotentialFromAssignment G X
      let D := slackFamilyFromLPAssignment G x Z X
      some ((List.ofFn p).flatMap ratWord ++ shoreListWord D)
    else none

/-- A list optimum of the serialized program decodes to the precise
least-slack certificate. Its flow columns are used directly to recover tight cuts. -/
private theorem least_slack_from_ordered_lp_optimum (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) (values : List ℚ)
    (hf : ListedLPFeasible (listedBoxedSlackLP G x Z) values)
    (ho : ∀ other : List ℚ, ListedLPFeasible (listedBoxedSlackLP G x Z) other →
      listedDot (listedBoxedSlackLP G x Z).1 other ≤ listedDot (listedBoxedSlackLP G x Z).1 values) :
    let p := slackPotentialFromAssignment G (slackLPAssignmentFromList G values)
    let D := slackFamilyFromLPAssignment G x Z (slackLPAssignmentFromList G values)
    D.Nodup ∧ G.admissibleFamily D.toFinset ∧ G.sameCutParity D.toFinset Z ∧
      G.slackPotential x p ∧ (∑ v ∈ Z, p v) = G.leastSlack x Z ∧
      G.familySlack x D.toFinset = G.leastSlack x Z ∧ D.toFinset.card ≤ Z.card * (univ \ Z).card ∧
      slackCertificateFromLPWord G x Z (values.flatMap ratWord) =
        some ((List.ofFn p).flatMap ratWord ++ shoreListWord D) := by
  intro p D
  let X := slackLPAssignmentFromList G values
  have hwidth : values.length = (slackLPColumnOrder G).length := hf.1.trans (List.length_map _)
  have hX : (slackLPColumnOrder G).map X = values := slack_lp_ordered_map_from_assignment G values hwidth
  have hrows := (listed_lp_feasibility_matches G x Z X).mp (hX.symm ▸ hf)
  have hopt (Y : SlackFlowColumn G → ℚ)
      (hY : ∀ r, boxedSlackLPRhs G x r ≤ ∑ a, boxedSlackLPMatrix G x r a * Y a) :
      (∑ a, slackLPObjectiveVector G Z a * Y a) ≤ ∑ a, slackLPObjectiveVector G Z a * X a := by
    have hh := ho _ ((listed_lp_feasibility_matches G x Z Y).mpr hY)
    rw [← hX] at hh
    change listedDot ((slackLPColumnOrder G).map (slackLPObjectiveVector G Z))
      ((slackLPColumnOrder G).map Y) ≤ listedDot ((slackLPColumnOrder G).map (slackLPObjectiveVector G Z))
      ((slackLPColumnOrder G).map X) at hh
    rw [listed_dot_in_column_order, listed_dot_in_column_order] at hh
    exact hh
  obtain ⟨hN, ha, hp, hfeas, hval, hfamily, hcard⟩ :=
    least_slack_from_boxed_lp_flow_columns G x hx Z X hrows hopt
  refine ⟨hN, ha, hp, hfeas, hval, hfamily, hcard, ?_⟩
  unfold slackCertificateFromLPWord
  rw [← List.append_nil (values.flatMap ratWord), read_slack_lp_assignment_prefix G values hwidth []]
  rfl

/-- The program sent through the word interface is feasible and its
listed rational optimum has exactly the least-slack value. -/
private theorem listed_slack_lp_optimum_exists (G : Instance) (x : Point G) (hx : G.BaseFeasible x)
    (Z : Shore G) :
    let lp := listedBoxedSlackLP G x Z
    ∃ values : List ℚ, ListedLPFeasible lp values ∧ listedDot lp.1 values = G.leastSlack x Z ∧
      ∀ other : List ℚ, ListedLPFeasible lp other → listedDot lp.1 other ≤ listedDot lp.1 values := by
  intro lp
  obtain ⟨X, hbase, hbox, hValue⟩ := boxed_slack_lp_optimum_exists G x hx Z
  let cols := slackLPColumnOrder G
  have hX := (boxed_slack_lp_rows_exact G x X).mpr ⟨hbase, hbox⟩
  have hList := (listed_lp_feasibility_matches G x Z X).mpr hX
  have hv : listedDot lp.1 (cols.map X) = G.leastSlack x Z := by
    change listedDot (cols.map (slackLPObjectiveVector G Z)) (cols.map X) = _
    rw [listed_dot_in_column_order]
    exact hValue
  refine ⟨cols.map X, hList, hv, fun other hOther => ?_⟩
  rw [hv]
  have hw : other.length = cols.length := hOther.1.trans (List.length_map _)
  let Y := slackLPAssignmentFromList G other
  have hy : cols.map Y = other := slack_lp_ordered_map_from_assignment G other hw
  have hr := ((boxed_slack_lp_rows_exact G x Y).mp
    ((listed_lp_feasibility_matches G x Z Y).mp (hy.symm ▸ hOther))).1
  rw [← hy]
  change listedDot (cols.map (slackLPObjectiveVector G Z)) (cols.map Y) ≤ _
  rw [listed_dot_in_column_order, slack_lp_dot_objective_eq]
  obtain ⟨pPlus, pMinus, f, hp⟩ := unpack_slack_lp_point G Y
  rw [hp] at hr ⊢
  have hFeas :=
    (slack_lp_rows_exact G x pPlus pMinus f).mp
      (fun r => (linear_form_dot_product (slackLPRow G x r).1
        (packSlackLPPoint G pPlus pMinus f)).symm ▸ hr r)
  have hPot := (slack_flow_lp_projection G x hx pPlus pMinus hFeas.1).mpr ⟨f, hFeas⟩
  have hBound := (leastSlack_min_max G x hx Z).2.2.2 _ hPot
  simpa only [packSlackLPPoint, Bool.false_eq_true, ite_false, ite_true] using hBound

end BoundedWeights.ExactLP
