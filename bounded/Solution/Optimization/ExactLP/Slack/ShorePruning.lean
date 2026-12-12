module

public import Solution.Optimization.ExactLP.Machines.BinaryIndices
public import Solution.Optimization.ExactLP.Slack.ResidualCuts
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Machines.BinaryIndices
import all Solution.Optimization.ExactLP.Slack.ResidualCuts

/-! # Shore-pair coverage, pruning, and certificate reports -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset
open Function Turing

private def slackFlowShorePairs {n : ℕ} (Z : Finset (Fin n)) : List (Fin n × Fin n) :=
  listCartesian ((List.finRange n).filter fun z => decide (z ∈ Z))
    ((List.finRange n).filter fun s => decide (s ∉ Z))

private theorem mem_slack_flow_shore_pairs {n : ℕ} (Z : Finset (Fin n)) {z s : Fin n} :
    (z, s) ∈ slackFlowShorePairs Z ↔ z ∈ Z ∧ s ∉ Z := by
  simp only [slackFlowShorePairs, listCartesian, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hz, _, hs, rfl, rfl⟩
    exact ⟨hz, hs⟩
  · intro h
    exact ⟨z, h.1, s, h.2, rfl, rfl⟩

private theorem slack_flow_shore_pairs_bound (G : Instance) (Z : Shore G) :
    (slackFlowShorePairs Z).length ≤ G.n ^ 2 := by
  rw [slackFlowShorePairs, list_cartesian_length, pow_two]
  exact Nat.mul_le_mul ((List.length_filter_le ..).trans_eq List.length_finRange)
    ((List.length_filter_le ..).trans_eq List.length_finRange)

private def slackFlowShoreBatchWord (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) : Word :=
  wordBatch ((slackFlowShorePairs Z).map (fun p => slackLPFlowShoreWord G x X p.1 p.2))

private def slackFlowShoreTableWord (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) : Word :=
  (slackFlowShorePairs Z).flatMap fun p => shoreWord (slackLPFlowShore G x X p.1 p.2)

private theorem slack_flow_shore_batch_word_bound (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) :
    (slackFlowShoreBatchWord G x Z X).length ≤ G.n ^ 2 * (4 * G.n ^ 2 + 8 * G.n + 5) := by
  simp only [slackFlowShoreBatchWord, wordBatch, List.flatMap_map]
  refine (list_flat_map_length_bound _ _ _ (fun p _ => ?_)).trans
    (Nat.mul_le_mul_right _ (slack_flow_shore_pairs_bound G Z))
  rw [batch_entry_word_length, slack_lp_flow_shore_word_length]
  omega

/-- Only pairs across the requested shore are needed. The same machine
runs residual reachability for each pair and returns the masks in order. -/
private theorem slack_flow_shore_batch_machine_computes (G : Instance) (x : Point G)
    (Z : Shore G) (X : SlackFlowColumn G → ℚ) :
    (batchMachine reachabilityMachine).computes (slackFlowShoreBatchWord G x Z X)
      (slackFlowShoreTableWord G x Z X) := by
  let pairs := slackFlowShorePairs Z
  let before (p : Fin G.n × Fin G.n) := slackLPFlowShoreWord G x X p.1 p.2
  let after (p : Fin G.n × Fin G.n) := shoreWord (slackLPFlowShore G x X p.1 p.2)
  have h (ps : List (Fin G.n × Fin G.n)) :
      List.Forall₂ reachabilityMachine.computes (ps.map before) (ps.map after) := by
    induction ps with
    | nil => exact .nil
    | cons p ps ih => exact .cons (slack_lp_flow_shore_machine_computes G x X p.1 p.2) ih
  simpa only [slackFlowShoreBatchWord, slackFlowShoreTableWord, pairs, before, after, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
    batch_machine_computes reachabilityMachine (pairs.map before) (pairs.map after) (h pairs)

private def shoreFromMask (n : ℕ) (w : Word) : Finset (Fin n) :=
  univ.filter fun v : Fin n => w[v.val]?.getD false

private theorem shore_mask_round_trip {n : ℕ} (U : Finset (Fin n)) : shoreFromMask n (vertexMask U) = U := by
  ext v
  simp only [shoreFromMask, mem_filter, mem_univ, true_and, vertexMask, List.getElem?_ofFn,
    dite_eq_left v.isLt, Option.getD_some, decide_eq_true_eq, Fin.eta]

private def readShoreMask (n : ℕ) (w : Word) : Option (Finset (Fin n) × Word) :=
  (readFixedBits n w).map fun (bits, rest) => (shoreFromMask n bits, rest)

private theorem read_shore_mask_prefix {n : ℕ} (U : Finset (Fin n)) (rest : Word) :
    readShoreMask n (vertexMask U ++ rest) = some (U, rest) := by
  have h := read_fixed_bits_prefix (vertexMask U) rest
  rw [show (vertexMask U).length = n from List.length_ofFn] at h
  simp only [readShoreMask, h, Option.map_some, shore_mask_round_trip]

private def slackShoreTableAt {n : ℕ} (pairs : List (Fin n × Fin n))
    (table : List (Finset (Fin n))) (z s : Fin n) : Finset (Fin n) :=
  table[pairs.idxOf (z, s)]?.getD ∅

private theorem slack_shore_table_at_map {n : ℕ} (pairs : List (Fin n × Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) (z s : Fin n) (h : (z, s) ∈ pairs) :
    slackShoreTableAt pairs (pairs.map fun p => M p.1 p.2) z s = M z s := by
  have hl := List.idxOf_lt_length_of_mem h
  simp only [slackShoreTableAt, List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem_idxOf hl,
    Option.map_some, Option.getD_some]

private theorem extend_by_intersecting_congr {α : Type*} [DecidableEq α]
    (Z : Finset α) (M N : α → Finset α) (A : Finset α) (h : ∀ v ∈ Z, M v = N v) :
    extendByIntersecting Z M A = extendByIntersecting Z N A := by
  ext v
  simp only [extendByIntersecting, mem_union, mem_biUnion, mem_filter]
  constructor
  · rintro (hv | ⟨u, ⟨hu, hi⟩, hv⟩)
    · exact Or.inl hv
    · rw [h u hu] at hi hv
      exact Or.inr ⟨u, ⟨hu, hi⟩, hv⟩
  · rintro (hv | ⟨u, ⟨hu, hi⟩, hv⟩)
    · exact Or.inl hv
    · rw [← h u hu] at hi hv
      exact Or.inr ⟨u, ⟨hu, hi⟩, hv⟩

private theorem recover_slack_family_congr {n : ℕ} (Z : Finset (Fin n))
    (M N : Fin n → Fin n → Finset (Fin n))
    (h : ∀ z ∈ Z, ∀ s ∉ Z, M z s = N z s) :
    recoverSlackCutFamily Z M = recoverSlackCutFamily Z N := by
  have hOrder : overlapShoreOrder Z M = overlapShoreOrder Z N := by
    unfold overlapShoreOrder
    apply List.flatMap_congr
    intro z hz
    apply List.map_congr_left
    intro s hs
    have hzZ : z ∈ Z := of_decide_eq_true (List.mem_filter.mp hz).2
    have hsZ : s ∉ Z := of_decide_eq_true (List.mem_filter.mp hs).2
    have hStep : extendByIntersecting Z (fun u => M u s) = extendByIntersecting Z (fun u => N u s) := by
      funext A
      exact extend_by_intersecting_congr Z _ _ A (fun u hu => h u hu s hsZ)
    simp only [overlapShore, hStep, h z hzZ s hsZ]
  simp only [recoverSlackCutFamily, hOrder]

private def readSlackFlowCutFamily {n : ℕ} (Z : Finset (Fin n)) (w : Word) :
    Option (List (Finset (Fin n)) × Word) :=
  let pairs := slackFlowShorePairs Z
  (readWordList (readShoreMask n) pairs.length w).map fun (table, rest) =>
    (recoverSlackCutFamily Z (slackShoreTableAt pairs table), rest)

/-- Decoding the batch output recovers the same attaining family as the
certificate decoder, with no requirement on table entries off the shore. -/
private theorem read_slack_flow_cut_family_prefix (G : Instance) (x : Point G) (Z : Shore G)
    (X : SlackFlowColumn G → ℚ) (rest : Word) :
    readSlackFlowCutFamily Z (slackFlowShoreTableWord G x Z X ++ rest) =
      some (slackFamilyFromLPAssignment G x Z X, rest) := by
  let pairs := slackFlowShorePairs Z
  let M := slackLPFlowShore G x X
  let table := pairs.map (fun p => M p.1 p.2)
  have hRead := read_word_list_prefix (readShoreMask G.n) vertexMask read_shore_mask_prefix table rest
  have hl : table.length = pairs.length := List.length_map _
  rw [hl] at hRead
  have hWire : table.flatMap vertexMask = slackFlowShoreTableWord G x Z X := by
    simp only [table, M, pairs, slackFlowShoreTableWord, List.flatMap_map]
    rfl
  rw [hWire] at hRead
  have hFamily : recoverSlackCutFamily Z (slackShoreTableAt pairs table) = slackFamilyFromLPAssignment G x Z X := by
    apply recover_slack_family_congr
    intro z hz s hs
    exact slack_shore_table_at_map pairs M z s ((mem_slack_flow_shore_pairs Z).mpr ⟨hz, hs⟩)
  change (readWordList (readShoreMask G.n) pairs.length (slackFlowShoreTableWord G x Z X ++ rest)).map
    (fun (table, tail) => (recoverSlackCutFamily Z (slackShoreTableAt pairs table), tail)) = _
  rw [hRead]
  simp only [Option.map_some, hFamily]

private def slackFlowReportContext (G : Instance) (Z : Shore G) (p : Fin G.n → ℚ) : Word :=
  List.replicate G.n true ++ false :: (shoreWord Z ++ (List.ofFn p).flatMap ratWord)

/-- Emit a report using only the vertex count, the requested shore, the
already encoded potential, and the returned matrix masks. -/
private def renderSlackFlowReport (w : Word) : Option Word :=
  (readSlackContext w).bind fun (context, table) =>
    (readUnaryLength context).bind fun (n, rest) =>
      (readShoreMask n rest).bind fun (Z, potential) =>
        (readSlackFlowCutFamily Z table).bind fun (D, tail) =>
          if tail = [] then some (potential ++ natWord D.length ++ D.flatMap vertexMask) else none

private theorem render_slack_flow_report (G : Instance) (Z : Shore G) (p : Fin G.n → ℚ)
    (table : Word) (D : List (Shore G)) (h : readSlackFlowCutFamily Z table = some (D, [])) :
    renderSlackFlowReport (slackContextWord (slackFlowReportContext G Z p) table) =
      some ((List.ofFn p).flatMap ratWord ++ shoreListWord D) := by
  have hZ := read_shore_mask_prefix Z ((List.ofFn p).flatMap ratWord)
  change readShoreMask G.n (shoreWord Z ++ (List.ofFn p).flatMap ratWord) = _ at hZ
  simp only [renderSlackFlowReport, read_slack_context_word, Option.bind_some, slackFlowReportContext,
    read_unary_length_prefix, hZ, h, ite_true, shoreListWord, List.append_assoc]
  rfl

/-- Use the certified batch machine between matrix preparation and report
emission. Only these two local transformations are assumed here. -/
private theorem slack_certificate_from_batch_machines (pack emit : PolyMachine)
    (hpack : ∀ (G : Instance) (x : Point G) (Z : Shore G) (body : Word) (X : SlackFlowColumn G → ℚ),
      readSlackLPAssignment G body = some (X, []) →
      pack.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body)
        (slackContextWord (slackFlowReportContext G Z (slackPotentialFromAssignment G X))
          (slackFlowShoreBatchWord G x Z X)))
    (hemit : ∀ wire report : Word, renderSlackFlowReport wire = some report → emit.computes wire report) :
    let reach := framePolyMachine (batchMachine reachabilityMachine) true
    let finish := composePolyMachines (composePolyMachines pack reach) emit
    ∀ (G : Instance) (x : Point G) (Z : Shore G) (body report : Word),
      slackCertificateFromLPWord G x Z body = some report →
      finish.computes (slackContextWord (graphWord G ++ pointWord x ++ shoreWord Z) body) report := by
  intro reach finish G x Z body report hReport
  unfold slackCertificateFromLPWord at hReport
  cases hRead : readSlackLPAssignment G body with
  | none =>
    simp only [hRead, Option.bind_none] at hReport
    cases hReport
  | some decoded =>
    obtain ⟨X, tail⟩ := decoded
    by_cases hTail : tail = []
    · subst tail
      let p := slackPotentialFromAssignment G X
      let D := slackFamilyFromLPAssignment G x Z X
      let context := slackFlowReportContext G Z p
      have h₁ := hpack G x Z body X hRead
      have h₂ := frame_machine_maps_payload (batchMachine reachabilityMachine) context
        (slackFlowShoreBatchWord G x Z X) (slackFlowShoreTableWord G x Z X)
        (slack_flow_shore_batch_machine_computes G x Z X)
      have hTable : readSlackFlowCutFamily Z (slackFlowShoreTableWord G x Z X) = some (D, []) := by
        simpa only [List.append_nil] using read_slack_flow_cut_family_prefix G x Z X []
      have h₃ := hemit _ _ (render_slack_flow_report G Z p (slackFlowShoreTableWord G x Z X) D hTable)
      simp only [hRead, Option.bind_some, ite_true, Option.some.injEq] at hReport
      rw [← hReport]
      exact compose_poly_machines_computes _ _ _ _ _
        (compose_poly_machines_computes _ _ _ _ _ h₁ h₂) h₃
    · simp only [hRead, Option.bind_some, ite_eq_right hTail] at hReport
      cases hReport

private theorem overlap_shore_order_map {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) :
    (slackFlowShorePairs Z).map (fun p => overlapShore Z M p.1 p.2) = overlapShoreOrder Z M := by
  simp only [slackFlowShorePairs, listCartesian, List.map_flatMap, List.map_map, Function.comp_def, overlapShoreOrder]

private def overlapShoreTableWord {n : ℕ} (Z : Finset (Fin n)) (M : Fin n → Fin n → Finset (Fin n)) : Word :=
  (overlapShoreOrder Z M).flatMap vertexMask

private def liveShoreMask {α : Type*} [DecidableEq α] (order : List α) (family : Finset α) : Word :=
  order.map fun A => decide (A ∈ family)

private def exceptShoreMask {α : Type*} [DecidableEq α] (order : List α) (A : α) : Word :=
  order.map fun B => decide (B ≠ A)

private def pairCoverageRows {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) : List Word :=
  (slackFlowShorePairs Z).map fun (z, s) => order.map fun A => decide (z ∈ A ∧ s ∉ A)

private theorem live_shore_mask_erase {α : Type*} [DecidableEq α] (order : List α) (D : Finset α) (A : α) :
    List.zipWith (· && ·) (liveShoreMask order D) (exceptShoreMask order A) = liveShoreMask order (D.erase A) := by
  induction order with
  | nil => rfl
  | cons B order ih =>
    simp only [liveShoreMask, exceptShoreMask, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, mem_erase, and_comm]

private theorem mask_product_on_list {α : Type*} (order : List α) (a b : α → Bool) :
    maskProduct (order.map a) (order.map b) = true ↔ ∃ v ∈ order, a v = true ∧ b v = true := by
  induction order with
  | nil => simp [maskProduct]
  | cons v order ih =>
    simp only [maskProduct, List.map_cons, List.zipWith_cons_cons, List.any_cons, id_eq] at ih ⊢
    rw [Bool.or_eq_true, ih, Bool.and_eq_true]
    constructor
    · rintro (hv | ⟨w, hw, h⟩)
      · exact ⟨v, List.mem_cons_self, hv⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, h⟩
    · rintro ⟨w, hw, h⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, h⟩

private theorem mask_product_pair_separates {n : ℕ} (order : List (Finset (Fin n))) (D : Finset (Finset (Fin n)))
    (hD : D ⊆ order.toFinset) (z s : Fin n) :
    maskProduct (order.map fun A => decide (z ∈ A ∧ s ∉ A)) (liveShoreMask order D) = true ↔
      ∃ A ∈ D, z ∈ A ∧ s ∉ A := by
  simp only [liveShoreMask, mask_product_on_list, decide_eq_true_eq]
  constructor
  · rintro ⟨A, _, hs, ha⟩
    exact ⟨A, ha, hs⟩
  · rintro ⟨A, ha, hs⟩
    exact ⟨A, List.mem_toFinset.mp (hD ha), hs, ha⟩

private theorem coverage_check_spec {n : ℕ} (Z : Finset (Fin n))
    (order : List (Finset (Fin n))) (D : Finset (Finset (Fin n))) (hD : D ⊆ order.toFinset) :
    (maskStep (pairCoverageRows Z order) (liveShoreMask order D)).all id = true ↔ SeparatesShore Z D := by
  simp only [maskStep, pairCoverageRows, List.map_map, List.all_map, Function.comp_def, id_eq,
    List.all_eq_true, SeparatesShore]
  constructor
  · intro h z hz s hs
    exact (mask_product_pair_separates order D hD z s).mp
      (h (z, s) (mem_slack_flow_shore_pairs Z |>.mpr ⟨hz, hs⟩))
  · intro h p hp
    obtain ⟨hz, hs⟩ := (mem_slack_flow_shore_pairs Z).mp hp
    exact (mask_product_pair_separates order D hD p.1 p.2).mpr (h p.1 hz p.2 hs)

private def pruneMaskStep (coverage : List Word) (live allowed : Word) : Word :=
  let trial := List.zipWith (· && ·) live allowed
  if (maskStep coverage trial).all id then trial else live

private theorem prune_mask_step_eq {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n)))
    (D : Finset (Finset (Fin n))) (hD : D ⊆ order.toFinset) (A : Finset (Fin n)) :
    pruneMaskStep (pairCoverageRows Z order) (liveShoreMask order D) (exceptShoreMask order A) =
      liveShoreMask order (dropRedundantShore Z D A) := by
  have ht := coverage_check_spec Z order (D.erase A) ((erase_subset _ _).trans hD)
  unfold pruneMaskStep
  rw [live_shore_mask_erase]
  by_cases h : SeparatesShore Z (D.erase A)
  · rw [ite_eq_left (ht.mpr h), dropRedundantShore, ite_eq_left h]
  · have he : (maskStep (pairCoverageRows Z order) (liveShoreMask order (D.erase A))).all id ≠ true :=
      fun hn => h (ht.mp hn)
    rw [ite_eq_right he, dropRedundantShore, ite_eq_right h]

private theorem drop_redundant_shore_subset {α : Type*} [Fintype α] [DecidableEq α] (Z : Finset α)
    (D : Finset (Finset α)) (A : Finset α) : dropRedundantShore Z D A ⊆ D := by
  unfold dropRedundantShore
  split
  · exact erase_subset _ _
  · exact Subset.rfl

private theorem prune_mask_fold_eq {n : ℕ} (Z : Finset (Fin n)) (order todo : List (Finset (Fin n)))
    (D : Finset (Finset (Fin n))) (hD : D ⊆ order.toFinset) :
    (todo.map (exceptShoreMask order)).foldl (pruneMaskStep (pairCoverageRows Z order)) (liveShoreMask order D) =
      liveShoreMask order (todo.foldl (dropRedundantShore Z) D) := by
  induction todo generalizing D with
  | nil => rfl
  | cons A todo ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [prune_mask_step_eq Z order D hD A]
    exact ih (dropRedundantShore Z D A) ((drop_redundant_shore_subset Z D A).trans hD)

private def lastOccurrenceMask {α : Type*} [DecidableEq α] : List α → Word
  | [] => []
  | A :: rest => decide (A ∉ rest) :: lastOccurrenceMask rest

private def keepShoreMask {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) : Word :=
  let coverage := pairCoverageRows Z order
  let live := (order.map (exceptShoreMask order)).foldl (pruneMaskStep coverage) (List.replicate order.length true)
  List.zipWith (· && ·) live (lastOccurrenceMask order)

private def selectByMask {α : Type*} (order : List α) (keep : Word) : List α :=
  (List.zipWith (fun A live => if live then some A else none) order keep).filterMap id

private theorem select_by_last_occurrence {α : Type*} [DecidableEq α] (order : List α) (D : Finset α) :
    selectByMask order (List.zipWith (· && ·) (liveShoreMask order D) (lastOccurrenceMask order)) =
      order.dedup.filter (fun A => decide (A ∈ D)) := by
  induction order with
  | nil => rfl
  | cons A order ih =>
    simp only [selectByMask, liveShoreMask, List.map_cons, lastOccurrenceMask, List.zipWith_cons_cons] at ih ⊢
    by_cases h : A ∈ order
    · simp only [h, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ite_false,
        List.filterMap_cons_none, id_eq, List.dedup_cons_of_mem h]
      exact ih
    · simp only [h, not_false_eq_true, decide_true, Bool.and_true, List.dedup_cons_of_notMem h, List.filter_cons]
      by_cases hA : A ∈ D
      · simp only [hA, decide_true, ite_true, List.filterMap_cons, id_eq]
        exact congrArg (List.cons A) ih
      · simp only [hA, decide_false, ite_false, Bool.false_eq_true, List.filterMap_cons_none, id_eq]
        exact ih

/-- Pruning tests a tentative deletion on every separating pair. Equal
candidate shores are discarded together, and the final scan keeps the last
occurrence to match the order of the certificate. -/
private theorem prune_slack_shore_order_eq_mask {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) :
    selectByMask order (keepShoreMask Z order) = pruneSlackShoreOrder Z order := by
  have hLive : List.replicate order.length true = liveShoreMask order order.toFinset := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro A hA
    exact (decide_eq_true (List.mem_toFinset.mpr hA)).symm
  unfold keepShoreMask pruneSlackShoreOrder
  dsimp only
  rw [hLive, prune_mask_fold_eq Z order order order.toFinset Subset.rfl]
  exact select_by_last_occurrence order _

private abbrev SlackReportHeader := (n : ℕ) × (Finset (Fin n) × Word)

private def readSlackReportHeader (w : Word) : Option SlackReportHeader :=
  (readUnaryLength w).bind fun (n, rest) =>
    (readShoreMask n rest).map fun (Z, potential) => ⟨n, Z, potential⟩

private abbrev ExpandedReportRows := (n : ℕ) × (Finset (Fin n) × Word × List (Finset (Fin n)))

private def readExpandedSlackReport (w : Word) : Option ExpandedReportRows :=
  (readSlackContext w).bind fun (context, table) =>
    (readSlackReportHeader context).bind fun ⟨n, Z, potential⟩ =>
      (readWordList (readShoreMask n) (slackFlowShorePairs Z).length table).bind fun (rows, tail) =>
        if tail = [] then some ⟨n, Z, potential, rows⟩ else none

private def renderExpandedSlackReport (w : Word) : Option Word :=
  (readExpandedSlackReport w).map fun ⟨_, Z, potential, rows⟩ =>
    let D := selectByMask rows (keepShoreMask Z rows)
    potential ++ natWord D.length ++ D.flatMap vertexMask

private theorem read_overlap_shore_table_prefix {n : ℕ} (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) (rest : Word) :
    readWordList (readShoreMask n) (slackFlowShorePairs Z).length (overlapShoreTableWord Z M ++ rest) =
      some (overlapShoreOrder Z M, rest) := by
  have hl : (overlapShoreOrder Z M).length = (slackFlowShorePairs Z).length := by
    rw [← overlap_shore_order_map, List.length_map]
  rw [← hl]
  exact read_word_list_prefix (readShoreMask n) vertexMask read_shore_mask_prefix (overlapShoreOrder Z M) rest

private theorem expanded_report_renders {n : ℕ} (context potential : Word) (Z : Finset (Fin n))
    (M : Fin n → Fin n → Finset (Fin n)) (h : readSlackReportHeader context = some ⟨n, Z, potential⟩) :
    let D := recoverSlackCutFamily Z M
    renderExpandedSlackReport (slackContextWord context (overlapShoreTableWord Z M)) =
      some (potential ++ natWord D.length ++ D.flatMap vertexMask) := by
  intro D
  have hr := read_overlap_shore_table_prefix Z M []
  rw [List.append_nil] at hr
  simp only [renderExpandedSlackReport, readExpandedSlackReport, read_slack_context_word, Option.bind_some,
    Option.map_some, h, hr, ite_true,
    prune_slack_shore_order_eq_mask]
  rfl

private abbrev AllWordMemory := Option Bool × Bool
private abbrev AllWordStmt := TM2.Stmt (fun _ : Unit => Bool) Unit AllWordMemory
private abbrev AllWordCfg := TM2.Cfg (fun _ : Unit => Bool) Unit AllWordMemory

private def allWordStmt : AllWordStmt :=
  .pop () (fun v b => (b, v.2 && b.getD true))
    (.branch (fun v => v.1.isSome)
      (.goto fun _ => ())
      (.push () Prod.snd (.load (fun _ => (none, true)) .halt)))

private abbrev allWordTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := AllWordMemory
  initialState := (none, true)
  m := fun _ => allWordStmt

private abbrev allWordAt (cache : Option Bool) (ok : Bool) (w : Word) : AllWordCfg :=
  ⟨some (), (cache, ok), fun _ => w⟩

private theorem all_word_step_bit (b : Bool) (w : Word) (cache : Option Bool) (ok : Bool) :
    allWordTM.step (allWordAt cache ok (b :: w)) = some (allWordAt (some b) (ok && b) w) := by
  change some (TM2.stepAux allWordStmt (cache, ok) (fun _ => b :: w)) = _
  simp only [allWordStmt, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some, Option.isSome_some,
    Bool.cond_true, unit_stack_update]

private theorem all_word_step_end (cache : Option Bool) (ok : Bool) :
    allWordTM.step (allWordAt cache ok []) = some (haltList allWordTM [ok]) := by
  change some (TM2.stepAux allWordStmt (cache, ok) (fun _ => [])) = _
  simp only [allWordStmt, TM2.stepAux, List.head?_nil, List.tail_nil, Option.getD_none, Option.isSome_none,
    Bool.and_true, Bool.cond_false, unit_stack_update]
  exact congrArg (fun S => some (⟨none, (none, true), S⟩ : AllWordCfg)) (by funext u; cases u; rfl)

private theorem all_word_runs (w : Word) (cache : Option Bool) (ok : Bool) :
    (fun c => c.bind allWordTM.step)^[w.length + 1] (some (allWordAt cache ok w)) =
      some (haltList allWordTM [ok && w.all id]) := by
  induction w generalizing cache ok with
  | nil =>
    rw [List.all_nil, Bool.and_true]
    exact all_word_step_end cache ok
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (fun c => c.bind allWordTM.step)^[w.length + 1]
      (allWordTM.step (allWordAt cache ok (b :: w))) = _
    rw [all_word_step_bit]
    exact (ih (some b) (ok && b)).trans (by
      simp only [List.all_cons, id_eq, Bool.and_assoc]
      rfl)

private noncomputable def allWordMachine : PolyMachine where
  tm := allWordTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.X + Polynomial.C 1

private theorem all_word_machine_computes (w : Word) : allWordMachine.computes w [w.all id] := by
  refine ⟨⟨⟨w.length + 1, ?_⟩, ?_⟩⟩
  · have hi : initList allWordTM w = allWordAt none true w := by
      have he : (initList allWordTM w).stk = fun _ => w := by funext u; cases u; rfl
      exact congrArg (fun S => (⟨some (), (none, true), S⟩ : AllWordCfg)) he
    change (fun c => c.bind allWordTM.step)^[w.length + 1]
      (some (initList allWordTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList allWordTM ([w.all id].map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi]
    have he := all_word_runs w none true
    rw [Bool.true_and] at he
    exact he
  · simp only [allWordMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, le_rfl]

private noncomputable def coverageCheckMachine : PolyMachine :=
  composePolyMachines reachabilityMachine allWordMachine

private theorem coverage_check_machine_computes (rows : List Word) (trial : Word)
    (hRows : ∀ row ∈ rows, row.length = trial.length) :
    coverageCheckMachine.computes (reachabilityWord 1 rows trial) [(maskStep rows trial).all id] :=
  compose_poly_machines_computes _ _ _ _ _ (reachability_machine_computes_rectangular rows trial hRows)
    (all_word_machine_computes (maskStep rows trial))

private def maskChoiceContext (yes no : Word) : Word :=
  false :: (yes.zip no).flatMap fun (a, b) => [a, b, true]

private inductive ChoicePhase
  | reverseInput | readFlag | selectBits | clear
  deriving DecidableEq

private instance : Fintype ChoicePhase where
  elems := {.reverseInput, .readFlag, .selectBits, .clear}
  complete p := by cases p <;> simp

private abbrev ChoiceMemory := Option Bool × Bool × Bool
private abbrev ChoiceStmt := TM2.Stmt (fun _ : Bool => Bool) ChoicePhase ChoiceMemory
private abbrev ChoiceCfg := TM2.Cfg (fun _ : Bool => Bool) ChoicePhase ChoiceMemory

private def choiceGoto (p : ChoicePhase) : ChoiceStmt := .goto fun _ => p

private def choicePop (stack : Bool) (q : ChoiceStmt) : ChoiceStmt :=
  .pop stack (fun v a => (a, v.2)) q

private def choiceBit (v : ChoiceMemory) : Bool := v.1.getD false

private def choiceProgram : ChoicePhase → ChoiceStmt
  | .reverseInput =>
    choicePop false (.branch (fun v => v.1.isSome)
      (.push true choiceBit (choiceGoto .reverseInput)) (choiceGoto .readFlag))
  | .readFlag => .pop true (fun _ b => (none, b.getD false, false)) (choiceGoto .selectBits)
  | .selectBits =>
    choicePop true (.branch choiceBit
      (.pop true (fun v b => (v.1, v.2.1, b.getD false))
        (.pop true (fun v a => (some (if v.2.1 then a.getD false else v.2.2), v.2))
          (.push false choiceBit (choiceGoto .selectBits))))
      (choiceGoto .clear))
  | .clear =>
    choicePop true (.branch (fun v => v.1.isSome) (choiceGoto .clear)
      (.load (fun _ => (none, false, false)) .halt))

private abbrev maskChoiceTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := ChoicePhase
  main := .reverseInput
  σ := ChoiceMemory
  initialState := (none, false, false)
  m := choiceProgram

private def choiceStacks (wire buffer : Word) (k : Bool) : Word := if k then buffer else wire

private theorem choice_update_wire (w b v : Word) :
    update (choiceStacks w b) false v = choiceStacks v b := by
  funext k
  cases k <;> rfl

private theorem choice_update_buffer (w b v : Word) :
    update (choiceStacks w b) true v = choiceStacks w v := by
  funext k
  cases k <;> rfl

private abbrev choiceAt (p : ChoicePhase) (cache : Option Bool) (flag saved : Bool)
    (w b : Word) : ChoiceCfg := ⟨some p, (cache, flag, saved), choiceStacks w b⟩

private abbrev choiceRun : Option ChoiceCfg → Option ChoiceCfg := fun c => c.bind maskChoiceTM.step

private theorem choice_run_after {a b c : ChoiceCfg} {n : ℕ}
    (hab : maskChoiceTM.step a = some b) (hbc : choiceRun^[n] (some b) = some c) :
    choiceRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change choiceRun^[n] (maskChoiceTM.step a) = some c
  rwa [hab]

private theorem choice_reverse_bit (b : Bool) (w a : Word) (cache : Option Bool) :
    maskChoiceTM.step (choiceAt .reverseInput cache false false (b :: w) a) =
      some (choiceAt .reverseInput (some b) false false w (b :: a)) := by
  change some (TM2.stepAux (choiceProgram .reverseInput) _ _) = _
  simp only [choiceProgram, choicePop, TM2.stepAux, choiceStacks, Bool.false_eq_true, ite_false, ite_true,
    List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, choiceBit,
    Option.getD_some, choiceGoto, choice_update_wire, choice_update_buffer]

private theorem choice_reverse_done (a : Word) (cache : Option Bool) :
    maskChoiceTM.step (choiceAt .reverseInput cache false false [] a) =
      some (choiceAt .readFlag none false false [] a) := by
  change some (TM2.stepAux (choiceProgram .reverseInput) _ _) = _
  simp only [choiceProgram, choicePop, TM2.stepAux, choiceStacks, Bool.false_eq_true, ite_false,
    List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, choiceGoto, choice_update_wire]

private theorem choice_reverse_runs (w a : Word) (cache : Option Bool) :
    choiceRun^[w.length + 1] (some (choiceAt .reverseInput cache false false w a)) =
      some (choiceAt .readFlag none false false [] (w.reverse ++ a)) := by
  induction w generalizing a cache with
  | nil => exact choice_reverse_done a cache
  | cons b w ih =>
    apply choice_run_after (choice_reverse_bit b w a cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append] using
      ih (b :: a) (some b)

private theorem choice_read_flag (flag : Bool) (w : Word) :
    maskChoiceTM.step (choiceAt .readFlag none false false [] (flag :: w)) =
      some (choiceAt .selectBits none flag false [] w) := by
  change some (TM2.stepAux (choiceProgram .readFlag) _ _) = _
  simp only [choiceProgram, TM2.stepAux, choiceStacks, ite_true, List.head?_cons, List.tail_cons,
    Option.getD_some, choiceGoto, choice_update_buffer]

private theorem choice_select_bits (flag a b saved : Bool) (w more : Word) (cache : Option Bool) :
    maskChoiceTM.step (choiceAt .selectBits cache flag saved w (true :: b :: a :: more)) =
      some (choiceAt .selectBits (some (if flag then a else b)) flag b ((if flag then a else b) :: w) more) := by
  change some (TM2.stepAux (choiceProgram .selectBits) _ _) = _
  simp only [choiceProgram, choicePop, TM2.stepAux, choiceStacks, ite_true, List.head?_cons,
    List.tail_cons, choiceBit, Option.getD_some, Bool.cond_true, choiceGoto, choice_update_buffer, choice_update_wire,
    Bool.false_eq_true, ite_false]

private theorem choice_select_done (flag saved : Bool) (w more : Word) (cache : Option Bool) :
    maskChoiceTM.step (choiceAt .selectBits cache flag saved w (false :: more)) =
      some (choiceAt .clear (some false) flag saved w more) := by
  change some (TM2.stepAux (choiceProgram .selectBits) _ _) = _
  simp only [choiceProgram, choicePop, TM2.stepAux, choiceStacks, ite_true, List.head?_cons, List.tail_cons,
    choiceBit, Option.getD_some, Bool.cond_false, choiceGoto, choice_update_buffer]

private theorem choice_select_runs (pairs : List (Bool × Bool)) (w more : Word) (cache : Option Bool) (flag saved : Bool) :
    ∃ last : Bool, choiceRun^[pairs.length + 1] (some (choiceAt .selectBits cache flag saved w
      (pairs.flatMap (fun (a, b) => [true, b, a]) ++ false :: more))) =
      some (choiceAt .clear (some false) flag last
        ((pairs.reverse.map fun (a, b) => if flag then a else b) ++ w) more) := by
  induction pairs generalizing w cache saved with
  | nil => exact ⟨saved, choice_select_done flag saved w more cache⟩
  | cons p pairs ih =>
    obtain ⟨a, b⟩ := p
    let next := if flag then a else b
    obtain ⟨last, he⟩ := ih (next :: w) (some next) b
    refine ⟨last, ?_⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    apply choice_run_after (choice_select_bits flag a b saved w _ cache)
    simpa only [List.reverse_cons, List.length_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, next] using he

private theorem choice_clear_bit (b flag saved : Bool) (w more : Word) (cache : Option Bool) :
    maskChoiceTM.step (choiceAt .clear cache flag saved w (b :: more)) =
      some (choiceAt .clear (some b) flag saved w more) := by
  change some (TM2.stepAux (choiceProgram .clear) _ _) = _
  simp only [choiceProgram, choicePop, TM2.stepAux, choiceStacks, ite_true, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, choiceGoto, choice_update_buffer]

private theorem choice_clear_done (flag saved : Bool) (w : Word) (cache : Option Bool) :
    maskChoiceTM.step (choiceAt .clear cache flag saved w []) = some (haltList maskChoiceTM w) := by
  change some (TM2.stepAux (choiceProgram .clear) _ _) = _
  simp only [choiceProgram, choicePop, TM2.stepAux, choiceStacks, ite_true, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, choice_update_buffer]
  have he : (haltList maskChoiceTM w).stk = choiceStacks w [] := by funext k; cases k <;> rfl
  exact congrArg (fun S => some (⟨none, (none, false, false), S⟩ : ChoiceCfg)) he.symm

private theorem choice_clear_runs (w more : Word) (cache : Option Bool) (flag saved : Bool) :
    choiceRun^[more.length + 1] (some (choiceAt .clear cache flag saved w more)) =
      some (haltList maskChoiceTM w) := by
  induction more generalizing cache with
  | nil => exact choice_clear_done flag saved w cache
  | cons b more ih => exact choice_run_after (choice_clear_bit b flag saved w more cache) (ih (some b))

private theorem choice_triples_reverse (pairs : List (Bool × Bool)) :
    (pairs.flatMap (fun (a, b) => [a, b, true])).reverse =
      pairs.reverse.flatMap (fun (a, b) => [true, b, a]) := by
  induction pairs with
  | nil => rfl
  | cons p pairs ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.flatMap_cons, List.reverse_cons, List.reverse_append, ih, List.flatMap_append]
    rfl

private theorem choice_context_length (yes no : Word) :
    (maskChoiceContext yes no).length = 3 * (yes.zip no).length + 1 := by
  unfold maskChoiceContext
  generalize yes.zip no = pairs
  simp only [List.length_cons]
  induction pairs with
  | nil => rfl
  | cons p pairs ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private noncomputable def maskChoiceMachine : PolyMachine where
  tm := maskChoiceTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 3 * Polynomial.X + Polynomial.C 6

/-- Apply a one-bit decision to two stored masks. Both masks are scanned
once, in reverse order, to leave the selected mask in the output stack. -/
private theorem mask_choice_machine_computes (yes no : Word) (flag : Bool)
    (hlen : yes.length = no.length) :
    maskChoiceMachine.computes (slackContextWord (maskChoiceContext yes no) [flag]) (if flag then yes else no) := by
  let pairs := yes.zip no
  let context := maskChoiceContext yes no
  let w := slackContextWord context [flag]
  let remaining := false :: List.replicate context.length true
  let chosen := if flag then yes else no
  have he : context.reverse = pairs.reverse.flatMap (fun (a, b) => [true, b, a]) ++ [false] := by
    unfold context maskChoiceContext
    rw [List.reverse_cons, choice_triples_reverse]
  have hw : w.reverse = flag :: (pairs.reverse.flatMap (fun (a, b) => [true, b, a]) ++ false :: remaining) := by
    simp only [w, slackContextWord, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.reverse_nil, List.nil_append, List.cons_append, he, remaining, List.append_assoc]
  have h₁ := choice_reverse_runs w [] none
  rw [List.append_nil, hw] at h₁
  have h₂ := choice_read_flag flag (pairs.reverse.flatMap (fun (a, b) => [true, b, a]) ++ false :: remaining)
  obtain ⟨last, h₃⟩ := choice_select_runs pairs.reverse [] remaining none flag false
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h₃
  have hc : (pairs.map fun (a, b) => if flag then a else b) = chosen := by
    cases flag
    · exact List.map_snd_zip hlen.ge
    · exact List.map_fst_zip hlen.le
  rw [hc] at h₃
  have h₄ := choice_clear_runs chosen remaining (some false) flag last
  let steps := remaining.length + 1 + (pairs.length + 1) + 1 + (w.length + 1)
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have hi : initList maskChoiceTM w = choiceAt .reverseInput none false false w [] := by
      have hs : (initList maskChoiceTM w).stk = choiceStacks w [] := by funext k; cases k <;> rfl
      exact congrArg (fun S => (⟨some .reverseInput, (none, false, false), S⟩ : ChoiceCfg)) hs
    change choiceRun^[steps] (some (initList maskChoiceTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList maskChoiceTM (chosen.map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, hi, steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply]
    change choiceRun^[remaining.length + 1 + (pairs.length + 1)]
      (maskChoiceTM.step (choiceAt .readFlag none false false []
        (flag :: (pairs.reverse.flatMap (fun (a, b) => [true, b, a]) ++ false :: remaining)))) = _
    rw [h₂, Function.iterate_add_apply, h₃]
    exact h₄
  · have hlen' : w.length = 2 * context.length + 2 := by
      simp only [w, slack_context_word_length, List.length_cons, List.length_nil]
    have hCtx : context.length = 3 * pairs.length + 1 := choice_context_length yes no
    have hr : remaining.length = context.length + 1 := by simp only [remaining, List.length_cons, List.length_replicate]
    simp only [maskChoiceMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ 3 * w.length + 6
    dsimp only [steps]
    omega

private noncomputable def pruneTrialMachine : PolyMachine :=
  composePolyMachines (framePolyMachine coverageCheckMachine true) maskChoiceMachine

private def pruneTrialWord (coverage : List Word) (live allowed : Word) : Word :=
  let trial := List.zipWith (· && ·) live allowed
  slackContextWord (maskChoiceContext trial live) (reachabilityWord 1 coverage trial)

private theorem prune_trial_machine_computes (coverage : List Word) (live allowed : Word)
    (hlen : live.length = allowed.length)
    (hRows : ∀ row ∈ coverage, row.length = live.length) :
    pruneTrialMachine.computes (pruneTrialWord coverage live allowed) (pruneMaskStep coverage live allowed) := by
  let trial := List.zipWith (· && ·) live allowed
  let flag := (maskStep coverage trial).all id
  have hLen : trial.length = live.length := by simp only [trial, List.length_zipWith, ← hlen, min_self]
  have h₁ := coverage_check_machine_computes coverage trial (fun row hr => (hRows row hr).trans hLen.symm)
  exact compose_poly_machines_computes _ _ _ _ _
    (frame_machine_maps_payload coverageCheckMachine (maskChoiceContext trial live) _ [flag] h₁)
    (mask_choice_machine_computes trial live flag hLen)

private theorem prune_shore_trial_machine_computes {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n)))
    (D : Finset (Finset (Fin n))) (hD : D ⊆ order.toFinset) (A : Finset (Fin n)) :
    pruneTrialMachine.computes (pruneTrialWord (pairCoverageRows Z order) (liveShoreMask order D) (exceptShoreMask order A))
      (liveShoreMask order (dropRedundantShore Z D A)) := by
  rw [← prune_mask_step_eq Z order D hD A]
  apply prune_trial_machine_computes
  · simp only [liveShoreMask, exceptShoreMask, List.length_map]
  · intro row hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    simp only [liveShoreMask, List.length_map]

private theorem prune_trial_word_length (coverage : List Word) (live allowed : Word)
    (hlen : live.length = allowed.length) (hsq : coverage.length = live.length)
    (hRows : ∀ row ∈ coverage, row.length = live.length) :
    (pruneTrialWord coverage live allowed).length = 2 * live.length ^ 2 + 9 * live.length + 6 := by
  let m := live.length
  let trial := List.zipWith (· && ·) live allowed
  have hLen : trial.length = m := by simp only [trial, m, List.length_zipWith, ← hlen, min_self]
  have hZip : (trial.zip live).length = m := by simp only [List.length_zip, hLen, m, min_self]
  change (slackContextWord (maskChoiceContext trial live) (reachabilityWord 1 coverage trial)).length = _
  rw [slack_context_word_length, choice_context_length, hZip]
  simp only [reachabilityWord, List.length_append, List.length_cons, List.length_replicate,
    mask_row_word_length, hLen, reach_matrix_word_length _ m hRows, hsq]
  change 2 * (3 * m + 1) + 1 + (1 + (2 * m + 1 + m * (2 * m + 1) + 1)) = _
  change _ = 2 * m ^ 2 + 9 * m + 6
  ring

private def pruneTrialTask (coverage : List Word) (allowed : Word) : Word :=
  maskRowWord allowed ++ maskMatrixWord coverage

private inductive PrunePackRegister
  | wire | length | scratch | live | context
  deriving DecidableEq

private instance : Fintype PrunePackRegister where
  elems := {.wire, .length, .scratch, .live, .context}
  complete k := by cases k <;> simp

private inductive PrunePackControl
  | readWidth | takeMask | zipMask
  deriving DecidableEq

private instance : Fintype PrunePackControl where
  elems := {.readWidth, .takeMask, .zipMask}
  complete k := by cases k <;> simp

private inductive PrunePackTransfer
  | prepareLive | prependTrial | prependContext | prependLength
  deriving DecidableEq

private instance : Fintype PrunePackTransfer where
  elems := {.prepareLive, .prependTrial, .prependContext, .prependLength}
  complete k := by cases k <;> simp

private abbrev PrunePackLabel := PrunePackControl ⊕ PrunePackTransfer
private abbrev PrunePackMemory := Option Bool × Bool
private abbrev PrunePackStmt := TM2.Stmt (fun _ : PrunePackRegister => Bool) PrunePackLabel PrunePackMemory
private abbrev PrunePackCfg := TM2.Cfg (fun _ : PrunePackRegister => Bool) PrunePackLabel PrunePackMemory

private def packGoto (p : PrunePackLabel) : PrunePackStmt := .goto fun _ => p

private def packPop (k : PrunePackRegister) (q : PrunePackStmt) : PrunePackStmt :=
  .pop k (fun v a => (a, v.2)) q

private def packBit (v : PrunePackMemory) : Bool := v.1.getD false

private def packHasBit (v : PrunePackMemory) : Bool := v.1.isSome

private def packMoveSource : PrunePackTransfer → PrunePackRegister
  | .prepareLive | .prependTrial => .scratch
  | .prependContext => .context
  | .prependLength => .length

private def packMoveTarget : PrunePackTransfer → PrunePackRegister
  | .prepareLive => .live
  | _ => .wire

private theorem pack_move_distinct (p : PrunePackTransfer) : packMoveTarget p ≠ packMoveSource p := by
  cases p <;> decide

private def packMoveFinish : PrunePackTransfer → PrunePackStmt
  | .prepareLive =>
    .push .context (fun _ => false) (.push .length (fun _ => true) (packGoto (.inl .zipMask)))
  | .prependTrial =>
    .push .wire (fun _ => false) (.push .wire (fun _ => true) (packGoto (.inr .prependContext)))
  | .prependContext => .push .wire (fun _ => false) (packGoto (.inr .prependLength))
  | .prependLength => .load (fun _ => (none, false)) .halt

private def packMove (p : PrunePackTransfer) : PrunePackStmt :=
  packPop (packMoveSource p) (.branch packHasBit
    (.push (packMoveTarget p) packBit (packGoto (.inr p))) (packMoveFinish p))

/-- While reading the allowed mask, each pair contributes a trial entry
and a pair of alternatives. The coverage matrix remains on the input tape. -/
private def packStoreZipCell : PrunePackStmt :=
  let advance := .push PrunePackRegister.length (fun _ => true)
    (.push .length (fun _ => true) (.push .length (fun _ => true) (packGoto (.inl .zipMask))))
  .push .context Prod.snd
    (.push .context packBit (.push .context (fun _ => true)
      (.push .scratch (fun _ => true) (.push .scratch Prod.snd advance))))

private def packZipCell : PrunePackStmt :=
  packPop .wire (.branch packHasBit
    (.pop .live (fun v b => (b, b.getD false && packBit v)) (.branch packHasBit packStoreZipCell .halt))
    .halt)

private def prunePackProgram : PrunePackLabel → PrunePackStmt
  | .inr p => packMove p
  | .inl .readWidth =>
    packPop .wire (.branch packHasBit
      (.branch packBit (.push .length (fun _ => true) (packGoto (.inl .readWidth))) (packGoto (.inl .takeMask)))
      .halt)
  | .inl .takeMask =>
    packPop .length (.branch packHasBit
      (packPop .wire (.branch packHasBit (.push .scratch packBit (packGoto (.inl .takeMask))) .halt))
      (packGoto (.inr .prepareLive)))
  | .inl .zipMask =>
    packPop .wire (.branch packHasBit
      (.branch packBit packZipCell (.push .scratch (fun _ => false) (packGoto (.inr .prependTrial)))) .halt)

private abbrev prunePackTM : FinTM2 where
  K := PrunePackRegister
  k₀ := .wire
  k₁ := .wire
  Γ := fun _ => Bool
  Λ := PrunePackLabel
  main := .inl .readWidth
  σ := PrunePackMemory
  initialState := (none, false)
  m := prunePackProgram

private def packRegisters (wire length scratch live context : Word) : PrunePackRegister → Word
  | .wire => wire
  | .length => length
  | .scratch => scratch
  | .live => live
  | .context => context

private theorem pack_set_wire (w l b a c v : Word) :
    update (packRegisters w l b a c) .wire v = packRegisters v l b a c := by
  funext k
  cases k <;> rfl

private theorem pack_set_length (w l b a c v : Word) :
    update (packRegisters w l b a c) .length v = packRegisters w v b a c := by
  funext k
  cases k <;> rfl

private theorem pack_set_scratch (w l b a c v : Word) :
    update (packRegisters w l b a c) .scratch v = packRegisters w l v a c := by
  funext k
  cases k <;> rfl

private theorem pack_set_live (w l b a c v : Word) :
    update (packRegisters w l b a c) .live v = packRegisters w l b v c := by
  funext k
  cases k <;> rfl

private theorem pack_set_context (w l b a c v : Word) :
    update (packRegisters w l b a c) .context v = packRegisters w l b a v := by
  funext k
  cases k <;> rfl

private abbrev packAt (p : PrunePackLabel) (cache : Option Bool) (saved : Bool)
    (w l b a c : Word) : PrunePackCfg := ⟨some p, (cache, saved), packRegisters w l b a c⟩

private abbrev packRun : Option PrunePackCfg → Option PrunePackCfg := fun c => c.bind prunePackTM.step

private theorem pack_run_after {a b c : PrunePackCfg} {n : ℕ}
    (hab : prunePackTM.step a = some b) (hbc : packRun^[n] (some b) = some c) :
    packRun^[n + 1] (some a) = some c := by
  rw [Function.iterate_succ_apply]
  change packRun^[n] (prunePackTM.step a) = some c
  rwa [hab]

private theorem pack_move_more (p : PrunePackTransfer) (S : PrunePackRegister → Word) (cache : Option Bool)
    (saved b : Bool) (bs : Word) (h : S (packMoveSource p) = b :: bs) :
    prunePackTM.step ⟨some (.inr p), (cache, saved), S⟩ =
      some (⟨some (.inr p), (some b, saved),
        update (update S (packMoveSource p) bs) (packMoveTarget p) (b :: S (packMoveTarget p))⟩ : PrunePackCfg) := by
  change some (TM2.stepAux (packMove p) (cache, saved) S) = _
  simp only [packMove, packPop, TM2.stepAux, h, List.head?_cons, List.tail_cons, packHasBit, Option.isSome_some,
    Bool.cond_true, packBit, Option.getD_some, packGoto, update_of_ne (pack_move_distinct p)]

private theorem pack_move_last (p : PrunePackTransfer) (S : PrunePackRegister → Word) (cache : Option Bool)
    (saved : Bool) (h : S (packMoveSource p) = []) :
    prunePackTM.step ⟨some (.inr p), (cache, saved), S⟩ =
      some (TM2.stepAux (packMoveFinish p) (none, saved) S) := by
  change some (TM2.stepAux (packMove p) (cache, saved) S) = _
  have hu : update S (packMoveSource p) [] = S := by rw [← h, update_eq_self]
  simp only [packMove, packPop, TM2.stepAux, h, List.head?_nil, List.tail_nil, packHasBit,
    Option.isSome_none, Bool.cond_false, hu]

private theorem pack_move_run_storage (p : PrunePackTransfer) (r : Word) (S : PrunePackRegister → Word)
    (h : S (packMoveSource p) = r) (saved : Bool) (cache : Option Bool) :
    packRun^[r.length + 1] (some (⟨some (.inr p), (cache, saved), S⟩ : PrunePackCfg)) =
      some (TM2.stepAux (packMoveFinish p) (none, saved)
        (update (update S (packMoveSource p) []) (packMoveTarget p) (r.reverse ++ S (packMoveTarget p)))) := by
  induction r generalizing S cache with
  | nil =>
    change prunePackTM.step ⟨some (.inr p), (cache, saved), S⟩ = _
    rw [pack_move_last p S cache saved h]
    have hu : update S (packMoveSource p) [] = S := by rw [← h, update_eq_self]
    simp only [hu, List.reverse_nil, List.nil_append, update_eq_self]
    rfl
  | cons b r ih =>
    apply pack_run_after (pack_move_more p S cache saved b r h)
    let S' := update (update S (packMoveSource p) r) (packMoveTarget p) (b :: S (packMoveTarget p))
    have hs : S' (packMoveSource p) = r := by
      simp only [S', update_of_ne (Ne.symm (pack_move_distinct p)), update_self]
    have he := ih S' hs (some b)
    apply he.trans
    have ht : S' (packMoveTarget p) = b :: S (packMoveTarget p) := update_self _ _ _
    simp only [ht, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    funext q
    by_cases h₁ : q = packMoveSource p
    · subst q
      simp only [update_of_ne (Ne.symm (pack_move_distinct p)), update_self]
    by_cases h₂ : q = packMoveTarget p
    · subst q
      simp only [update_self]
    simp only [S', update_of_ne h₁, update_of_ne h₂]

private theorem pack_move_runs (p : PrunePackTransfer) (S : PrunePackRegister → Word) (saved : Bool)
    (cache : Option Bool) :
    packRun^[(S (packMoveSource p)).length + 1] (some (⟨some (.inr p), (cache, saved), S⟩ : PrunePackCfg)) =
      some (TM2.stepAux (packMoveFinish p) (none, saved)
        (update (update S (packMoveSource p) []) (packMoveTarget p)
          ((S (packMoveSource p)).reverse ++ S (packMoveTarget p)))) :=
  pack_move_run_storage p _ S rfl saved cache

private theorem pack_read_width_bit (w l : Word) (cache : Option Bool) :
    prunePackTM.step (packAt (.inl .readWidth) cache false (true :: w) l [] [] []) =
      some (packAt (.inl .readWidth) (some true) false w (true :: l) [] [] []) := by
  change some (TM2.stepAux (prunePackProgram (.inl .readWidth)) _ _) = _
  simp only [prunePackProgram, packPop, TM2.stepAux, packRegisters, List.head?_cons, List.tail_cons, packHasBit,
    Option.isSome_some, Bool.cond_true, packBit, Option.getD_some, packGoto, pack_set_wire, pack_set_length]

private theorem pack_read_width_end (w l : Word) (cache : Option Bool) :
    prunePackTM.step (packAt (.inl .readWidth) cache false (false :: w) l [] [] []) =
      some (packAt (.inl .takeMask) (some false) false w l [] [] []) := by
  change some (TM2.stepAux (prunePackProgram (.inl .readWidth)) _ _) = _
  simp only [prunePackProgram, packPop, TM2.stepAux, packRegisters, List.head?_cons, List.tail_cons, packHasBit,
    Option.isSome_some, Bool.cond_true, Bool.cond_false, packBit, Option.getD_some, packGoto, pack_set_wire]

private theorem pack_read_width_runs (n : ℕ) (w l : Word) (cache : Option Bool) :
    packRun^[n + 1] (some (packAt (.inl .readWidth) cache false (List.replicate n true ++ false :: w) l [] [] [])) =
      some (packAt (.inl .takeMask) (some false) false w (List.replicate n true ++ l) [] [] []) := by
  induction n generalizing l cache with
  | zero => exact pack_read_width_end w l cache
  | succ n ih =>
    apply pack_run_after (pack_read_width_bit _ l cache)
    simpa only [List.replicate_succ', List.append_eq_has_append, List.append_assoc, List.singleton_append] using
      ih (true :: l) (some true)

private theorem pack_take_mask_bit (b : Bool) (w l scratch : Word) (cache : Option Bool) :
    prunePackTM.step (packAt (.inl .takeMask) cache false (b :: w) (true :: l) scratch [] []) =
      some (packAt (.inl .takeMask) (some b) false w l (b :: scratch) [] []) := by
  change some (TM2.stepAux (prunePackProgram (.inl .takeMask)) _ _) = _
  simp only [prunePackProgram, packPop, TM2.stepAux, packRegisters, List.head?_cons, List.tail_cons, packHasBit,
    Option.isSome_some, Bool.cond_true, packBit, Option.getD_some, packGoto, pack_set_wire, pack_set_length,
    pack_set_scratch]

private theorem pack_take_mask_end (w scratch : Word) (cache : Option Bool) :
    prunePackTM.step (packAt (.inl .takeMask) cache false w [] scratch [] []) =
      some (packAt (.inr .prepareLive) none false w [] scratch [] []) := by
  change some (TM2.stepAux (prunePackProgram (.inl .takeMask)) _ _) = _
  simp only [prunePackProgram, packPop, TM2.stepAux, packRegisters, List.head?_nil, List.tail_nil, packHasBit,
    Option.isSome_none, Bool.cond_false, packGoto, pack_set_length]

private theorem pack_take_mask_runs (live w scratch : Word) (cache : Option Bool) :
    packRun^[live.length + 1] (some (packAt (.inl .takeMask) cache false (live ++ w)
      (List.replicate live.length true) scratch [] [])) =
      some (packAt (.inr .prepareLive) none false w [] (live.reverse ++ scratch) [] []) := by
  induction live generalizing scratch cache with
  | nil => exact pack_take_mask_end w scratch cache
  | cons b live ih =>
    apply pack_run_after (pack_take_mask_bit b _ _ scratch cache)
    simpa only [List.reverse_cons, List.length_cons, List.append_eq_has_append, List.append_assoc,
      List.singleton_append] using ih (b :: scratch) (some b)

private theorem pack_prepare_zip (live tail : Word) :
    packRun^[live.length + 1 + (live.length + 1) + (live.length + 1)]
      (some (initList prunePackTM (slackContextWord live tail))) =
      some (packAt (.inl .zipMask) none false tail [true] [] live [false]) := by
  let w := slackContextWord live tail
  have hi : initList prunePackTM w = packAt (.inl .readWidth) none false w [] [] [] [] := by
    have hs : (initList prunePackTM w).stk = packRegisters w [] [] [] [] := by
      funext k
      cases k <;> rfl
    exact congrArg (fun S => (⟨some (.inl .readWidth), (none, false), S⟩ : PrunePackCfg)) hs
  have h₁ := pack_read_width_runs live.length (live ++ tail) [] none
  have h₂ := pack_take_mask_runs live tail [] (some false)
  rw [List.append_nil] at h₁ h₂
  have h₃ := pack_move_runs .prepareLive (packRegisters tail [] live.reverse [] []) false none
  simp only [packMoveSource, packMoveTarget, packRegisters, List.length_reverse, List.reverse_reverse, List.append_nil,
    pack_set_scratch, pack_set_live, packMoveFinish, TM2.stepAux, packGoto, pack_set_context, pack_set_length] at h₃
  rw [hi, Function.iterate_add_apply]
  change packRun^[live.length + 1 + (live.length + 1)]
    (packRun^[live.length + 1] (some (packAt (.inl .readWidth) none false
      (List.replicate live.length true ++ false :: (live ++ tail)) [] [] [] []))) = _
  rw [h₁, Function.iterate_add_apply, h₂]
  exact h₃

private theorem pack_zip_bit (b a saved : Bool) (w k scratch live ctx : Word) (cache : Option Bool) :
    prunePackTM.step (packAt (.inl .zipMask) cache saved (true :: a :: w) k scratch (b :: live) ctx) =
      some (packAt (.inl .zipMask) (some b) (b && a) w (true :: true :: true :: k)
        ((b && a) :: true :: scratch) live (true :: b :: (b && a) :: ctx)) := by
  change some (TM2.stepAux (prunePackProgram (.inl .zipMask)) _ _) = _
  simp only [prunePackProgram, packZipCell, packStoreZipCell, packPop, TM2.stepAux, packRegisters, List.head?_cons, List.tail_cons,
    packHasBit, Option.isSome_some, Bool.cond_true, packBit, Option.getD_some, packGoto, pack_set_wire,
    pack_set_live, pack_set_context, pack_set_scratch, pack_set_length]

private theorem pack_zip_end (w k scratch ctx : Word) (cache : Option Bool) (saved : Bool) :
    prunePackTM.step (packAt (.inl .zipMask) cache saved (false :: w) k scratch [] ctx) =
      some (packAt (.inr .prependTrial) (some false) saved w k (false :: scratch) [] ctx) := by
  change some (TM2.stepAux (prunePackProgram (.inl .zipMask)) _ _) = _
  simp only [prunePackProgram, packPop, TM2.stepAux, packRegisters, List.head?_cons, List.tail_cons,
    packHasBit, Option.isSome_some, Bool.cond_true, Bool.cond_false, packBit, Option.getD_some,
    packGoto, pack_set_wire, pack_set_scratch]

private theorem pack_zip_runs (live allowed w k scratch ctx : Word) (cache : Option Bool) (saved : Bool)
    (hlen : live.length = allowed.length) :
    let trial := List.zipWith (· && ·) live allowed
    ∃ final : Bool, packRun^[live.length + 1]
      (some (packAt (.inl .zipMask) cache saved (maskRowWord allowed ++ w) k scratch live ctx)) =
      some (packAt (.inr .prependTrial) (some false) final w (List.replicate (3 * live.length) true ++ k)
        ((maskRowWord trial).reverse ++ scratch) [] (((trial.zip live).flatMap (fun (a, b) => [a, b, true])).reverse ++ ctx)) := by
  induction live generalizing allowed k scratch ctx cache saved with
  | nil =>
    have hn : allowed = [] := List.length_eq_zero_iff.mp hlen.symm
    subst allowed
    exact ⟨saved, pack_zip_end w k scratch ctx cache saved⟩
  | cons b live ih =>
    cases allowed with
    | nil => simp at hlen
    | cons a allowed =>
      have ht : live.length = allowed.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      let bit := b && a
      obtain ⟨final, he⟩ := ih allowed (true :: true :: true :: k) (bit :: true :: scratch)
        (true :: b :: bit :: ctx) (some b) bit ht
      refine ⟨final, ?_⟩
      apply pack_run_after (pack_zip_bit b a saved (maskRowWord allowed ++ w) k scratch live ctx cache)
      apply he.trans
      have hr : ∀ bs c, maskRowWord (c :: bs) = true :: c :: maskRowWord bs := fun _ _ => rfl
      rw [List.length_cons, Nat.mul_add, List.replicate_add]
      simp only [List.zipWith_cons_cons, List.zip_cons_cons, hr, List.reverse_cons, List.flatMap_cons,
        List.append_assoc, List.cons_append, List.nil_append, bit]
      rfl

private theorem pack_print_trial (trial ctx k tail : Word) (saved : Bool) :
    packRun^[(maskRowWord trial).length + 1]
      (some (packAt (.inr .prependTrial) (some false) saved tail k (maskRowWord trial).reverse [] ctx)) =
      some (packAt (.inr .prependContext) none saved (true :: false :: (maskRowWord trial ++ tail)) k [] [] ctx) := by
  have h := pack_move_runs .prependTrial (packRegisters tail k (maskRowWord trial).reverse [] ctx) saved (some false)
  simpa only [packMoveSource, packMoveTarget, packRegisters, List.length_reverse, List.reverse_reverse,
    pack_set_scratch, pack_set_wire, packMoveFinish, TM2.stepAux, packGoto] using h

private theorem pack_print_context (ctx k w : Word) (saved : Bool) :
    packRun^[ctx.length + 1] (some (packAt (.inr .prependContext) none saved w k [] [] ctx.reverse)) =
      some (packAt (.inr .prependLength) none saved (false :: (ctx ++ w)) k [] [] []) := by
  have h := pack_move_runs .prependContext (packRegisters w k [] [] ctx.reverse) saved none
  simpa only [packMoveSource, packMoveTarget, packRegisters, List.length_reverse, List.reverse_reverse,
    pack_set_context, pack_set_wire, packMoveFinish, TM2.stepAux, packGoto] using h

private theorem pack_print_length (n : ℕ) (w : Word) (saved : Bool) :
    packRun^[n + 1] (some (packAt (.inr .prependLength) none saved w (List.replicate n true) [] [] [])) =
      some (haltList prunePackTM (List.replicate n true ++ w)) := by
  have h := pack_move_runs .prependLength (packRegisters w (List.replicate n true) [] [] []) saved none
  simp only [packMoveSource, packMoveTarget, packRegisters, List.length_replicate, List.reverse_replicate,
    pack_set_length, pack_set_wire, packMoveFinish, TM2.stepAux] at h
  have hs : (haltList prunePackTM (List.replicate n true ++ w)).stk =
      packRegisters (List.replicate n true ++ w) [] [] [] [] := by
    funext k
    cases k <;> rfl
  exact h.trans (congrArg (fun S => some (⟨none, (none, false), S⟩ : PrunePackCfg)) hs.symm)

private noncomputable def prunePackerMachine : PolyMachine where
  tm := prunePackTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.C 12 * Polynomial.X + Polynomial.C 10

/-- Format the trial and current masks for the deletion test. The coverage
matrix is a suffix of both words and is retained in place. -/
private theorem prune_packer_machine_computes (coverage : List Word) (live allowed : Word)
    (hlen : live.length = allowed.length) :
    prunePackerMachine.computes (slackContextWord live (pruneTrialTask coverage allowed))
      (pruneTrialWord coverage live allowed) := by
  let matrix := maskMatrixWord coverage
  let trial := List.zipWith (· && ·) live allowed
  let ctx := maskChoiceContext trial live
  let w := slackContextWord live (pruneTrialTask coverage allowed)
  have ht : trial.length = live.length := by simp only [trial, List.length_zipWith, ← hlen, min_self]
  have hctx : ctx.length = 3 * live.length + 1 := by
    rw [choice_context_length, List.length_zip, ht, min_self]
  have htWord : (maskRowWord trial).length = 2 * live.length + 1 := by rw [mask_row_word_length, ht]
  let steps := ctx.length + 1 + (ctx.length + 1) + ((maskRowWord trial).length + 1) +
    (live.length + 1) + (live.length + 1 + (live.length + 1) + (live.length + 1))
  refine ⟨⟨⟨steps, ?_⟩, ?_⟩⟩
  · have h₁ := pack_prepare_zip live (pruneTrialTask coverage allowed)
    obtain ⟨saved, h₂⟩ := pack_zip_runs live allowed matrix [true] [] [false] none false hlen
    rw [List.append_nil] at h₂
    have hk : List.replicate (3 * live.length) true ++ [true] = List.replicate ctx.length true := by
      rw [hctx, List.replicate_succ']
    rw [hk] at h₂
    have hc : (((trial.zip live).flatMap (fun (a, b) => [a, b, true])).reverse ++ [false]) = ctx.reverse := by
      change _ = (false :: (trial.zip live).flatMap (fun (a, b) => [a, b, true])).reverse
      rw [List.reverse_cons]
    rw [hc] at h₂
    have h₃ := pack_print_trial trial ctx.reverse (List.replicate ctx.length true) matrix saved
    have h₄ := pack_print_context ctx (List.replicate ctx.length true) (true :: false :: (maskRowWord trial ++ matrix)) saved
    have h₅ := pack_print_length ctx.length (false :: (ctx ++ true :: false :: (maskRowWord trial ++ matrix))) saved
    change packRun^[steps] (some (initList prunePackTM (w.map (Equiv.refl Bool).symm))) =
      some (haltList prunePackTM ((pruneTrialWord coverage live allowed).map (Equiv.refl Bool).symm))
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, steps]
    rw [Function.iterate_add_apply, h₁, Function.iterate_add_apply]
    change packRun^[ctx.length + 1 + (ctx.length + 1) + ((maskRowWord trial).length + 1)]
      (packRun^[live.length + 1] (some (packAt (.inl .zipMask) none false (maskRowWord allowed ++ matrix)
        [true] [] live [false]))) = _
    rw [h₂, Function.iterate_add_apply, h₃, Function.iterate_add_apply, h₄]
    exact h₅
  · have hw : live.length ≤ w.length := by
      change live.length ≤ (slackContextWord live (pruneTrialTask coverage allowed)).length
      rw [slack_context_word_length]
      omega
    simp only [prunePackerMachine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    change steps ≤ 12 * w.length + 10
    dsimp only [steps]
    omega

private abbrev GuardStmt := TM2.Stmt (fun _ : Unit => Bool) Bool (Option Bool)
private abbrev GuardCfg := TM2.Cfg (fun _ : Unit => Bool) Bool (Option Bool)

private def guardWordProgram : Bool → GuardStmt
  | false => .pop () (fun _ a => a)
    (.branch (fun a => a.getD false) (.load (fun _ => none) .halt) (.goto fun _ => true))
  | true => .pop () (fun _ a => a)
    (.branch Option.isSome (.goto fun _ => true) .halt)

private abbrev guardWordTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := guardWordProgram

private abbrev guardAt (phase : Option Bool) (cache : Option Bool) (w : Word) : GuardCfg :=
  ⟨phase, cache, fun _ => w⟩

private abbrev guardRun : Option GuardCfg → Option GuardCfg := fun c => c.bind guardWordTM.step

private theorem guard_step_keep (w : Word) :
    guardWordTM.step (guardAt (some false) none (true :: w)) = some (guardAt none none w) := by
  change some (TM2.stepAux (guardWordProgram false) none (fun _ => true :: w)) = _
  simp only [guardWordProgram, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some,
    Bool.cond_true, unit_stack_update]

private theorem guard_step_drop (w : Word) :
    guardWordTM.step (guardAt (some false) none (false :: w)) = some (guardAt (some true) (some false) w) := by
  change some (TM2.stepAux (guardWordProgram false) none (fun _ => false :: w)) = _
  simp only [guardWordProgram, TM2.stepAux, List.head?_cons, List.tail_cons, Option.getD_some,
    Bool.cond_false, unit_stack_update]

private theorem guard_clear_bit (b : Bool) (w : Word) (cache : Option Bool) :
    guardWordTM.step (guardAt (some true) cache (b :: w)) = some (guardAt (some true) (some b) w) := by
  change some (TM2.stepAux (guardWordProgram true) cache (fun _ => b :: w)) = _
  simp only [guardWordProgram, TM2.stepAux, List.head?_cons, List.tail_cons, Option.isSome_some,
    Bool.cond_true, unit_stack_update]

private theorem guard_clear_empty (cache : Option Bool) :
    guardWordTM.step (guardAt (some true) cache []) = some (guardAt none none []) := by
  change some (TM2.stepAux (guardWordProgram true) cache (fun _ => [])) = _
  simp only [guardWordProgram, TM2.stepAux, List.head?_nil, List.tail_nil, Option.isSome_none,
    Bool.cond_false, unit_stack_update]

private theorem guard_clear_runs (w : Word) (cache : Option Bool) :
    guardRun^[w.length + 1] (some (guardAt (some true) cache w)) = some (guardAt none none []) := by
  induction w generalizing cache with
  | nil => exact guard_clear_empty cache
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change guardRun^[w.length + 1] (guardWordTM.step (guardAt (some true) cache (b :: w))) = _
    rw [guard_clear_bit]
    exact ih (some b)

private theorem guard_initial (w : Word) : initList guardWordTM w = guardAt (some false) none w := by
  have hs : (initList guardWordTM w).stk = fun _ => w := by funext u; cases u; rfl
  exact congrArg (fun S => (⟨some false, none, S⟩ : GuardCfg)) hs

private theorem guard_halted (w : Word) : haltList guardWordTM w = guardAt none none w := by
  have hs : (haltList guardWordTM w).stk = fun _ => w := by funext u; cases u; rfl
  exact congrArg (fun S => (⟨none, none, S⟩ : GuardCfg)) hs

private noncomputable def guardWordMachine : PolyMachine where
  tm := guardWordTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  timeBound := Polynomial.X + Polynomial.C 1

/-- A flag either leaves the supplied row in the output stack or clears it. -/
private theorem guard_word_machine_computes (keep : Bool) (w : Word) :
    guardWordMachine.computes (keep :: w) (if keep then w else []) := by
  cases keep
  · refine ⟨⟨⟨w.length + 1 + 1, ?_⟩, ?_⟩⟩
    · change guardRun^[w.length + 1 + 1]
        (some (initList guardWordTM ((false :: w).map (Equiv.refl Bool).symm))) =
        some (haltList guardWordTM ([].map (Equiv.refl Bool).symm))
      simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, guard_initial, guard_halted,
        Function.iterate_succ_apply]
      change guardRun^[w.length + 1] (guardWordTM.step (guardAt (some false) none (false :: w))) = _
      rw [guard_step_drop]
      exact guard_clear_runs w (some false)
    · simp only [guardWordMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, List.length_cons, le_rfl]
  · refine ⟨⟨⟨1, ?_⟩, ?_⟩⟩
    · change guardRun^[1] (some (initList guardWordTM ((true :: w).map (Equiv.refl Bool).symm))) =
        some (haltList guardWordTM (w.map (Equiv.refl Bool).symm))
      simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, guard_initial, guard_halted, Function.iterate_one]
      exact guard_step_keep w
    · simp only [guardWordMachine, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, List.length_cons]
      omega

private def flaggedShoreRowsWord {n : ℕ} (order : List (Finset (Fin n))) (flags : Word) : Word :=
  wordBatch ((order.zip flags).map fun (A, keep) => keep :: vertexMask A)

private theorem flagged_shore_rows_flatten {n : ℕ} (order : List (Finset (Fin n))) (flags : Word) :
    (order.zip flags).flatMap (fun (A, keep) => if keep then vertexMask A else []) =
      (selectByMask order flags).flatMap vertexMask := by
  induction order generalizing flags with
  | nil => cases flags <;> rfl
  | cons A order ih =>
    cases flags with
    | nil => rfl
    | cons b flags =>
      cases b <;>
        simp only [List.zip_cons_cons, List.flatMap_cons, selectByMask, List.zipWith_cons_cons,
          Bool.false_eq_true, ite_false, ite_true, List.filterMap_cons, id_eq, List.nil_append] at ih ⊢
      · exact ih flags
      · rw [ih flags]

private theorem flagged_shore_rows_machine_computes {n : ℕ} (order : List (Finset (Fin n))) (flags : Word) :
    (batchMachine guardWordMachine).computes (flaggedShoreRowsWord order flags)
      ((selectByMask order flags).flatMap vertexMask) := by
  let pairs := order.zip flags
  let input (p : Finset (Fin n) × Bool) := p.2 :: vertexMask p.1
  let output (p : Finset (Fin n) × Bool) := if p.2 then vertexMask p.1 else []
  have h (ps : List (Finset (Fin n) × Bool)) :
      List.Forall₂ guardWordMachine.computes (ps.map input) (ps.map output) := by
    induction ps with
    | nil => exact .nil
    | cons p ps ih => exact .cons (guard_word_machine_computes p.2 (vertexMask p.1)) ih
  rw [← flagged_shore_rows_flatten order flags]
  simpa only [flaggedShoreRowsWord, pairs, input, output, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
    batch_machine_computes guardWordMachine (pairs.map input) (pairs.map output) (h pairs)

private theorem prune_shore_rows_machine_computes {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) :
    (batchMachine guardWordMachine).computes (flaggedShoreRowsWord order (keepShoreMask Z order))
      ((pruneSlackShoreOrder Z order).flatMap vertexMask) := by
  rw [← prune_slack_shore_order_eq_mask Z order]
  exact flagged_shore_rows_machine_computes order (keepShoreMask Z order)

private def planExpandedSlackReport (w : Word) : Option Word :=
  (readExpandedSlackReport w).map fun ⟨_, Z, potential, rows⟩ =>
    let keep := keepShoreMask Z rows
    slackContextWord (potential ++ natWord (selectByMask rows keep).length) (flaggedShoreRowsWord rows keep)

/-- Once the pruning decisions and row count are available, the selected
rows and preserved prefix are assembled by verified stack machines. -/
private theorem expanded_slack_report_from_plan (plan : PolyMachine)
    (hPlan : ∀ w packed : Word, planExpandedSlackReport w = some packed → plan.computes w packed) :
    let printRows := framePolyMachine (batchMachine guardWordMachine) true
    let emit := composePolyMachines (composePolyMachines plan printRows) stripPrefixMachine
    ∀ w report : Word, renderExpandedSlackReport w = some report → emit.computes w report := by
  intro printRows emit w report h
  unfold renderExpandedSlackReport at h
  cases hRows : readExpandedSlackReport w with
  | none => simp [hRows] at h
  | some decoded =>
    obtain ⟨n, Z, potential, rows⟩ := decoded
    let keep := keepShoreMask Z rows
    let context := potential ++ natWord (selectByMask rows keep).length
    simp only [hRows, Option.map_some, Option.some.injEq] at h
    have hPacked : planExpandedSlackReport w = some (slackContextWord context (flaggedShoreRowsWord rows keep)) := by
      simp only [planExpandedSlackReport, hRows, Option.map_some, context, keep]
    have hPrint := frame_machine_maps_payload (batchMachine guardWordMachine) context
      (flaggedShoreRowsWord rows keep) ((selectByMask rows keep).flatMap vertexMask)
      (flagged_shore_rows_machine_computes rows keep)
    rw [← h]
    exact compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _ (hPlan _ _ hPacked) hPrint)
      (strip_prefix_machine_computes context ((selectByMask rows keep).flatMap vertexMask))

private noncomputable def packedPruneMachine : PolyMachine :=
  composePolyMachines prunePackerMachine pruneTrialMachine

private theorem packed_prune_machine_computes (coverage : List Word) (live allowed : Word)
    (hlen : live.length = allowed.length) (hRows : ∀ row ∈ coverage, row.length = live.length) :
    packedPruneMachine.computes (slackContextWord live (pruneTrialTask coverage allowed))
      (pruneMaskStep coverage live allowed) :=
  compose_poly_machines_computes _ _ _ _ _ (prune_packer_machine_computes coverage live allowed hlen)
    (prune_trial_machine_computes coverage live allowed hlen hRows)

private theorem prune_mask_step_length (coverage : List Word) (live allowed : Word)
    (h : live.length = allowed.length) : (pruneMaskStep coverage live allowed).length = live.length := by
  unfold pruneMaskStep
  dsimp only
  split
  · simp only [List.length_zipWith, ← h, min_self]
  · rfl

private theorem prune_mask_step_empty_coverage (live allowed : Word) :
    pruneMaskStep [] live allowed = List.zipWith (· && ·) live allowed := rfl

private theorem packed_prune_fold_relation (coverage : List Word) (live : Word) (allowed : List Word)
    (last : Word) (hRows : ∀ row ∈ coverage, row.length = live.length)
    (hAllowed : ∀ m ∈ allowed, m.length = live.length) (hLast : last.length = live.length) :
    WidthPreservingWordFold packedPruneMachine live
      (allowed.map (pruneTrialTask coverage) ++ [pruneTrialTask [] last])
      (List.zipWith (· && ·) (allowed.foldl (pruneMaskStep coverage) live) last) := by
  induction allowed generalizing live with
  | nil =>
    have hStep := packed_prune_machine_computes [] live last hLast.symm (by simp)
    have hWidth := (prune_mask_step_length [] live last hLast.symm).symm
    simpa only [List.map_nil, List.nil_append, List.foldl_nil, prune_mask_step_empty_coverage] using
      WordFoldTrace.cons hStep hWidth (WordFoldTrace.nil _)
  | cons a allowed ih =>
    have ha := (hAllowed a List.mem_cons_self).symm
    let next := pruneMaskStep coverage live a
    have hStep := packed_prune_machine_computes coverage live a ha hRows
    have hw : next.length = live.length := prune_mask_step_length coverage live a ha
    have hTail := ih next (fun row hr => (hRows row hr).trans hw.symm)
      (fun m hm => (hAllowed m (List.mem_cons_of_mem _ hm)).trans hw.symm) (hLast.trans hw.symm)
    simpa only [List.map_cons, List.cons_append, List.foldl_cons] using WordFoldTrace.cons hStep hw.symm hTail

private theorem last_occurrence_mask_length {α : Type*} [DecidableEq α] (xs : List α) :
    (lastOccurrenceMask xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [lastOccurrenceMask, List.length_cons, ih]

private def pruneFoldTasksFromMasks (coverage : Word) (allowed : List Word) (last : Word) : List Word :=
  allowed.map (fun bits => maskRowWord bits ++ coverage) ++ [pruneTrialTask [] last]

private def pruneFoldTasksWithCoverage {n : ℕ} (coverage : Word) (rows : List (Finset (Fin n))) : List Word :=
  pruneFoldTasksFromMasks coverage (rows.map (exceptShoreMask rows)) (lastOccurrenceMask rows)

private def pruneFoldTasks {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) : List Word :=
  pruneFoldTasksWithCoverage (maskMatrixWord (pairCoverageRows Z order)) order

private def pruneFoldWord {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) : Word :=
  slackContextWord (List.replicate order.length true) (wordBatch (pruneFoldTasks Z order))

private noncomputable def pruneFoldMachine : PolyMachine :=
  wordFoldMachine packedPruneMachine

/-- All candidate deletions run in order. A final task with no coverage
constraints clears all but the last occurrence of each selected shore. -/
private theorem prune_fold_execution_trace {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) :
    WidthPreservingWordFold packedPruneMachine (List.replicate order.length true)
      (pruneFoldTasks Z order) (keepShoreMask Z order) := by
  let coverage := pairCoverageRows Z order
  let initial := List.replicate order.length true
  let allowed := order.map (exceptShoreMask order)
  have hRows : ∀ row ∈ coverage, row.length = initial.length := by
    intro row hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    simp only [initial, List.length_replicate, List.length_map]
  have hAllowed : ∀ m ∈ allowed, m.length = initial.length := by
    intro m hm
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hm
    simp only [initial, exceptShoreMask, List.length_replicate, List.length_map]
  have hLast : (lastOccurrenceMask order).length = initial.length := by
    simp only [initial, List.length_replicate, last_occurrence_mask_length]
  have hf := packed_prune_fold_relation coverage initial allowed (lastOccurrenceMask order) hRows hAllowed hLast
  simpa only [pruneFoldTasks, pruneFoldTasksWithCoverage, pruneFoldTasksFromMasks, pruneTrialTask, keepShoreMask,
    coverage, initial, allowed, List.map_map, Function.comp_def] using hf

private theorem prune_fold_machine_computes {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) :
    pruneFoldMachine.computes (pruneFoldWord Z order) (keepShoreMask Z order) :=
  word_fold_machine_computes packedPruneMachine _ _ _ (prune_fold_execution_trace Z order)

private theorem prune_fold_preserves_mask_width {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) :
    (keepShoreMask Z order).length = order.length := by
  simpa only [List.length_replicate] using
    width_preserving_word_fold_length packedPruneMachine (prune_fold_execution_trace Z order)

private theorem prune_fold_task_length {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n)))
    (allowed : Word) (h : allowed.length = order.length) :
    (pruneTrialTask (pairCoverageRows Z order) allowed).length =
      (2 * order.length + 1) * ((slackFlowShorePairs Z).length + 1) := by
  have hm : ∀ row ∈ pairCoverageRows Z order, row.length = order.length := by
    intro r hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact List.length_map _
  rw [pruneTrialTask, List.length_append, mask_row_word_length, h, reach_matrix_word_length _ _ hm]
  simp only [pairCoverageRows, List.length_map]
  ring

private theorem prune_fold_word_length {n : ℕ} (Z : Finset (Fin n)) (order : List (Finset (Fin n))) :
    (pruneFoldWord Z order).length =
      order.length * (2 * (2 * order.length + 1) * ((slackFlowShorePairs Z).length + 1) + 1) +
        6 * order.length + 4 := by
  let m := order.length
  let r := (slackFlowShorePairs Z).length
  let make (A : Finset (Fin n)) := pruneTrialTask (pairCoverageRows Z order) (exceptShoreMask order A)
  let final := pruneTrialTask [] (lastOccurrenceMask order)
  have hEntry (A : Finset (Fin n)) : (batchEntryWord (make A)).length = 2 * (2 * m + 1) * (r + 1) + 1 := by
    change (batchEntryWord (pruneTrialTask (pairCoverageRows Z order) (exceptShoreMask order A))).length = _
    have ha : (exceptShoreMask order A).length = order.length := List.length_map _
    rw [batch_entry_word_length, prune_fold_task_length Z order _ ha]
    change 2 * ((2 * m + 1) * (r + 1)) + 1 = _
    ring
  have hFinal : (batchEntryWord final).length = 4 * m + 3 := by
    change (batchEntryWord (pruneTrialTask [] (lastOccurrenceMask order))).length = _
    simp only [batch_entry_word_length, pruneTrialTask, List.length_append, mask_row_word_length,
      last_occurrence_mask_length, maskMatrixWord, List.flatMap_nil, List.length_nil, Nat.add_zero]
    change 2 * (2 * m + 1) + 1 = _
    ring
  have hBatch : (wordBatch (order.map make)).length = m * (2 * (2 * m + 1) * (r + 1) + 1) := by
    simp only [wordBatch, List.flatMap_map, List.length_flatMap, hEntry,
      List.map_const', List.sum_replicate, nsmul_eq_mul, m]
    rfl
  simp only [pruneFoldWord, pruneFoldTasks, pruneFoldTasksWithCoverage, pruneFoldTasksFromMasks,
    List.map_map, Function.comp_def]
  change (slackContextWord (List.replicate m true) (wordBatch (order.map make ++ [final]))).length = _
  rw [slack_context_word_length]
  have hAppend : wordBatch (order.map make ++ [final]) = wordBatch (order.map make) ++ batchEntryWord final := by
    simp only [wordBatch, List.flatMap_append, List.flatMap_singleton]
  rw [hAppend, List.length_replicate, List.length_append, hBatch, hFinal]
  change _ = m * (2 * (2 * m + 1) * (r + 1) + 1) + 6 * m + 4
  ring

private theorem selected_mask_length_count {α : Type*} (rows : List α) (flags : Word)
    (h : rows.length = flags.length) : (selectByMask rows flags).length = flags.countP id := by
  induction rows generalizing flags with
  | nil =>
    have hf : flags = [] := List.length_eq_zero_iff.mp h.symm
    subst flags
    rfl
  | cons A rows ih =>
    cases flags with
    | nil => simp at h
    | cons b flags =>
      have hf : rows.length = flags.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h
      have hlen := ih flags hf
      cases b <;>
        simp only [selectByMask, List.zipWith_cons_cons, Bool.false_eq_true, ite_false, ite_true, List.filterMap_cons,
          id_eq, List.length_cons, List.countP_cons, Nat.add_zero] at hlen ⊢ <;> rw [hlen]

private theorem count_selected_rows_machine_computes {α : Type*} (rows : List α) (flags : Word)
    (h : rows.length = flags.length) :
    countFlagsMachine.computes flags (natWord (selectByMask rows flags).length) := by
  rw [selected_mask_length_count rows flags h]
  exact count_flags_machine_computes flags

private def preparePruningReport (w : Word) : Option Word :=
  (readExpandedSlackReport w).map fun ⟨_, Z, _, rows⟩ => pruneFoldWord Z rows

private def formatPruningPlan (w : Word) : Option Word :=
  (readSlackContext w).bind fun (source, counted) =>
    (readSlackContext counted).bind fun (flags, encodedCount) =>
      (readExpandedSlackReport source).map fun ⟨_, _, potential, rows⟩ =>
        slackContextWord (potential ++ encodedCount) (flaggedShoreRowsWord rows flags)

/-- The verified pruning loop and count writer run between preparing the
coverage tasks and packing the already counted row flags for printing. -/
private theorem expanded_pruning_plan_from_machines (prepare finish : PolyMachine)
    (hPrepare : ∀ w tasks : Word, preparePruningReport w = some tasks → prepare.computes w tasks)
    (hFinish : ∀ w output : Word, formatPruningPlan w = some output → finish.computes w output) :
    let setup := framePolyMachine prepare false
    let prune := framePolyMachine pruneFoldMachine true
    let count := framePolyMachine (framePolyMachine countFlagsMachine false) true
    let plan := composePolyMachines (composePolyMachines (composePolyMachines setup prune) count) finish
    ∀ w output : Word, planExpandedSlackReport w = some output → plan.computes w output := by
  intro setup prune count plan w output h
  unfold planExpandedSlackReport at h
  cases hp : readExpandedSlackReport w with
  | none => simp [hp] at h
  | some decoded =>
    obtain ⟨n, Z, potential, rows⟩ := decoded
    let tasks := pruneFoldWord Z rows
    let keep := keepShoreMask Z rows
    let encodedCount := natWord (selectByMask rows keep).length
    have h₁ := hPrepare w tasks (by simp only [preparePruningReport, hp, Option.map_some, tasks])
    have h₂ : pruneFoldMachine.computes tasks keep := prune_fold_machine_computes Z rows
    have hCount := count_selected_rows_machine_computes rows keep (prune_fold_preserves_mask_width Z rows).symm
    have hCounted := frame_machine_retains_input countFlagsMachine keep encodedCount hCount
    have h₃ := frame_machine_maps_payload (framePolyMachine countFlagsMachine false) w keep
      (slackContextWord keep encodedCount) hCounted
    have h₄ := hFinish (slackContextWord w (slackContextWord keep encodedCount)) output (by
      simpa only [formatPruningPlan, read_slack_context_word, Option.bind_some, hp, Option.map_some, keep, encodedCount] using h)
    exact compose_poly_machines_computes _ _ _ _ _
      (compose_poly_machines_computes _ _ _ _ _
        (compose_poly_machines_computes _ _ _ _ _
          (frame_machine_retains_input prepare w tasks h₁)
          (frame_machine_maps_payload pruneFoldMachine w tasks keep h₂)) h₃) h₄

end BoundedWeights.ExactLP
