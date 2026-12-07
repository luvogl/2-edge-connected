module

public import Solution.Optimization.ExactLP.Foundation
import Solution.Optimization.ExactLP.Imports
import all Solution.Optimization.ExactLP.Foundation

/-! # Fundamental cuts, tree half-rows, and supported connectors -/

public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

open Finset

noncomputable section
open Classical

/-! ### Fundamental cuts and the tree half-rows -/

private def insideEdges (G : Instance) (E : Finset (Edge G)) (U : Shore G) :
    Finset (Edge G) :=
  E.filter fun e => (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U

private theorem connected_card_lower (G : Instance) (E : Finset (Edge G))
    (hE : G.Connected E) : G.n ≤ E.card + 1 := by
  classical
  have grow (k : ℕ) (hk : k < G.n) :
      ∃ U : Shore G, U.card = k + 1 ∧ k ≤ (insideEdges G E U).card := by
    induction k with
    | zero =>
      let v : Fin G.n := ⟨0, by have := G.two_vertices; omega⟩
      exact ⟨{v}, card_singleton _, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨U, hU, hcount⟩ := ih (by omega)
      have hp : G.Proper U := by
        refine ⟨card_pos.mp (by omega), ?_⟩
        intro heq
        rw [heq, card_univ, Fintype.card_fin] at hU
        omega
      obtain ⟨e, he⟩ := hE U hp
      have heE := (mem_filter.mp he).1
      have hc := (mem_filter.mp he).2
      have hv : ∃ v : Fin G.n, v ∉ U ∧
          (G.ends e).1 ∈ insert v U ∧ (G.ends e).2 ∈ insert v U := by
        rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact ⟨_, hb, mem_insert_of_mem ha, mem_insert_self _ _⟩
        · exact ⟨_, ha, mem_insert_self _ _, mem_insert_of_mem hb⟩
      obtain ⟨v, hv, hv₁, hv₂⟩ := hv
      have hne : e ∉ insideEdges G E U := by
        intro hh
        have hboth := (mem_filter.mp hh).2
        rcases hc with hc | hc
        · exact hc.2 hboth.2
        · exact hc.2 hboth.1
      have hsub : insert e (insideEdges G E U) ⊆ insideEdges G E (insert v U) := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact mem_filter.mpr ⟨heE, hv₁, hv₂⟩
        · obtain ⟨hjE, h₁, h₂⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨hjE, mem_insert_of_mem h₁, mem_insert_of_mem h₂⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem hne] at hcard
      exact ⟨insert v U, by rw [card_insert_of_notMem hv, hU], by omega⟩
  obtain ⟨U, _, hU⟩ := grow (G.n - 1) (by have := G.two_vertices; omega)
  have hsub : insideEdges G E U ⊆ E := filter_subset _ _
  have := card_le_card hsub
  omega

private theorem nonempty_cut_proper (G : Instance) (E : Finset (Edge G)) (U : Shore G)
    (h : (G.edgeCut E U).Nonempty) : G.Proper U := by
  obtain ⟨e, he⟩ := h
  have hc := (mem_filter.mp he).2
  rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨_, h₁⟩, fun hU => h₂ (hU ▸ mem_univ _)⟩
  · exact ⟨⟨_, h₁⟩, fun hU => h₂ (hU ▸ mem_univ _)⟩

private theorem tree_fundamental_cut (G : Instance) (Q : Purchase G)
    (hQ : G.CompletesTree Q) (e : Edge G) (he : e ∈ G.installed Q) :
    ∃ U : Shore G, G.edgeCut (G.installed Q) U = {e} := by
  classical
  have hnot : ¬ G.Connected ((G.installed Q).erase e) := by
    intro h
    have hn := connected_card_lower G _ h
    rw [card_erase_of_mem he, Instance.installed, card_disjSum, card_univ, Fintype.card_fin] at hn
    have hcount := hQ.2
    have := G.two_vertices
    omega
  simp only [Instance.Connected, not_forall, not_nonempty_iff_eq_empty] at hnot
  obtain ⟨U, hU, hz⟩ := hnot
  have hpos := hQ.1 U hU
  rw [edgeCut_erase] at hz
  obtain ⟨j, hj⟩ := hpos
  have hje : j = e := by
    by_contra hn
    have hh := mem_erase.mpr ⟨hn, hj⟩
    rw [hz] at hh
    exact notMem_empty j hh
  refine ⟨U, eq_singleton_iff_unique_mem.mpr ?_⟩
  refine ⟨hje ▸ hj, ?_⟩
  intro i hi
  by_contra hn
  have hh := mem_erase.mpr ⟨hn, hi⟩
  rw [hz] at hh
  exact notMem_empty i hh

private theorem crosses_symmetric_difference (G : Instance) (U W : Shore G)
    (ends : Fin G.n × Fin G.n) :
    G.crosses ((U \ W) ∪ (W \ U)) ends ↔
      (G.crosses U ends ∧ ¬ G.crosses W ends) ∨
        (G.crosses W ends ∧ ¬ G.crosses U ends) := by
  by_cases h₁ : ends.1 ∈ U <;> by_cases h₂ : ends.2 ∈ U <;>
    by_cases h₃ : ends.1 ∈ W <;> by_cases h₄ : ends.2 ∈ W <;>
    simp [Instance.crosses, crossesShore, h₁, h₂, h₃, h₄]

private theorem same_cut_crosses (G : Instance) (E : Finset (Edge G)) (hE : G.Connected E)
    (U W : Shore G) (hcut : G.edgeCut E U = G.edgeCut E W)
    (ends : Fin G.n × Fin G.n) : G.crosses U ends ↔ G.crosses W ends := by
  classical
  let X := (U \ W) ∪ (W \ U)
  have hx : G.edgeCut E X = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨hm, hc⟩ := mem_filter.mp he
    have hh : G.crosses U (G.ends e) ↔ G.crosses W (G.ends e) := by
      have hh' : e ∈ G.edgeCut E U ↔ e ∈ G.edgeCut E W := by rw [hcut]
      rw [Instance.edgeCut, Instance.edgeCut, mem_filter, mem_filter] at hh'
      simpa [hm] using hh'
    rw [crosses_symmetric_difference, hh] at hc
    simp at hc
  have htriv : X = ∅ ∨ X = univ := by
    by_contra! hn
    have hh := hE X ⟨hn.1, hn.2⟩
    rw [hx] at hh
    exact not_nonempty_empty hh
  have hxc : ¬ G.crosses X ends := by
    rcases htriv with h | h <;> simp [h, Instance.crosses, crossesShore]
  have hh := crosses_symmetric_difference G U W ends
  change ¬ G.crosses ((U \ W) ∪ (W \ U)) ends at hxc
  rw [hh] at hxc
  constructor
  · intro h
    by_contra hn
    exact hxc (Or.inl ⟨h, hn⟩)
  · intro h
    by_contra hn
    exact hxc (Or.inr ⟨h, hn⟩)

private theorem cut_singleton_paid (G : Instance) (Q : Purchase G)
    (U : Shore G) (i : Edge G) (hcut : G.edgeCut (G.installed Q) U = {i})
    (e : Fin G.m) (he : e ∈ Q) :
    e ∈ G.cutLinks U ↔ Sum.inr e = i := by
  have hh : Sum.inr e ∈ G.edgeCut (G.installed Q) U ↔ Sum.inr e ∈ ({i} : Finset (Edge G)) := by
    rw [hcut]
  rw [edgeCut_installed] at hh
  simpa [he] using hh

private theorem cut_singleton_free_card (G : Instance) (Q : Purchase G)
    (U : Shore G) (i : Edge G) (hcut : G.edgeCut (G.installed Q) U = {i}) :
    (G.cutFree U).card = if i.isLeft then 1 else 0 := by
  rw [edgeCut_installed] at hcut
  have hh := congrArg Finset.toLeft hcut
  cases i with
  | inl j =>
    have hs : ({Sum.inl j} : Finset (Edge G)).toLeft = {j} := by ext a; simp
    rw [hs, toLeft_disjSum] at hh
    simp [hh]
  | inr j =>
    have hs : ({Sum.inr j} : Finset (Edge G)).toLeft = ∅ := by ext a; simp
    rw [hs, toLeft_disjSum] at hh
    simp [hh]

private theorem cutLinks_mem_crosses (G : Instance) (U : Shore G) (e : Fin G.m) :
    e ∈ G.cutLinks U ↔ G.crosses U (G.link e) := by
  classical
  rw [Instance.cutLinks, mem_filter]
  simp

private theorem halfCeil_nat (n : ℕ) :
    halfCeil (n : ℤ) = (((n + 1) / 2 : ℕ) : ℤ) := by
  unfold halfCeil
  omega

/-- Half-sums of displayed singleton installed cuts round up the number of
selected bridge labels. An upper box cancels each paid bridge column. -/
theorem installed_bridge_half_rows (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (Q : Purchase G) (K : Finset (Edge G)) (hK : K ⊆ G.installed Q)
    (U : Edge G → Shore G) (hcut : ∀ i ∈ K, G.edgeCut (G.installed Q) (U i) = {i}) :
    (((K.card + 1) / 2 : ℕ) : ℚ) ≤
      ∑ e ∈ Finset.univ \ Q,
        let hits := (K.filter fun i => e ∈ G.cutLinks (U i)).card
        (((hits + 1) / 2 : ℕ) : ℚ) * x e := by
  classical
  let D := K.image U
  let B := K.toRight
  let I := D.image RowIndex.cut ∪ B.image RowIndex.upper
  have hsumCut (f : Shore G → ℤ) : (∑ W ∈ D, f W) = ∑ i ∈ K, f (U i) := by
    apply sum_image
    intro i hi j hj h
    have hij : ({i} : Finset (Edge G)) = {j} := by rw [← hcut i hi, ← hcut j hj, h]
    exact singleton_injective hij
  have hD : G.admissibleFamily D := by
    intro W hW
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hW
    apply nonempty_cut_proper G (G.installed Q)
    rw [hcut i hi]
    exact singleton_nonempty _
  have hB : B ⊆ Q := by
    intro e he
    have hi := hK (mem_toRight.mp he)
    simpa [Instance.installed] using hi
  have hrhs : (G.halfRow I).rhs = halfCeil (K.card : ℤ) := by
    change halfCeil (∑ i ∈ I, (G.baseRow i).rhs) = _
    rw [cutUpper_sum G D B, hsumCut]
    have hh (i : Edge G) (hi : i ∈ K) :
        (G.baseRow (.cut (U i))).rhs = if i.isLeft then 1 else 2 := by
      have hf := cut_singleton_free_card G Q _ _ (hcut i hi)
      cases i <;> simp_all [Instance.baseRow]
    rw [sum_congr rfl hh, sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp only [Instance.baseRow, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.false_eq_true, ite_true, ite_false, sum_const, nsmul_eq_mul, mul_one,
      mul_neg, B]
    have hc := card_toLeft_add_card_toRight (u := K)
    congr 1
    omega
  have hcoeff (e : Fin G.m) :
      (G.halfRow I).coeff e =
        if e ∈ Q then 0 else halfCeil ((K.filter fun i => e ∈ G.cutLinks (U i)).card : ℤ) := by
    change halfCeil (∑ i ∈ I, (G.baseRow i).coeff e) = _
    rw [cutUpper_sum G D B, hsumCut]
    simp only [Instance.baseRow]
    have hupper : (∑ j ∈ B, (if e = j then -1 else 0 : ℤ)) =
        if e ∈ B then -1 else 0 := by simp
    rw [hupper]
    by_cases he : e ∈ Q
    · have hsum : (∑ i ∈ K, (if e ∈ G.cutLinks (U i) then 1 else 0 : ℤ)) =
          if e ∈ B then 1 else 0 := by
        rw [sum_congr rfl (fun i hi => ite_congr
          (propext (cut_singleton_paid G Q (U i) i (hcut i hi) e he))
          (fun _ => rfl) (fun _ => rfl))]
        simp [B, eq_comm]
      rw [hsum]
      by_cases hb : e ∈ B <;> simp [he, hb, halfCeil]
    · have hb : e ∉ B := fun h => he (hB h)
      rw [sum_boole]
      simp [he, hb]
  have hrow := hx (G.halfRow I) (Or.inr ⟨I, cutUpper_valid G D hD B, rfl⟩)
  unfold Row.Holds at hrow
  rw [hrhs, halfCeil_nat, Int.cast_natCast] at hrow
  have hterm (e : Fin G.m) :
      ((G.halfRow I).coeff e : ℚ) * x e =
        if e ∈ univ \ Q then
          ((((K.filter fun i => e ∈ G.cutLinks (U i)).card + 1) / 2 : ℕ) : ℚ) * x e else 0 := by
    by_cases he : e ∈ Q
    · simp [hcoeff, he]
    · rw [hcoeff, ite_eq_right he, halfCeil_nat, Int.cast_natCast]
      simp [he]
  simpa only [hterm, ← sum_filter, filter_mem_eq_inter, univ_inter] using hrow

theorem tree_odd_set (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (Q : Purchase G) (hQ : G.CompletesTree Q) (K : Finset (Edge G))
    (hK : K ⊆ G.installed Q) (_hodd : Odd K.card) :
    (((K.card + 1) / 2 : ℕ) : ℚ) ≤
      ∑ e ∈ Finset.univ \ Q,
        let hits := (G.treePath Q (G.link e) ∩ K).card
        (((hits + 1) / 2 : ℕ) : ℚ) * x e := by
  classical
  let U : Edge G → Shore G := fun i =>
    if hi : i ∈ G.installed Q then (tree_fundamental_cut G Q hQ i hi).choose else ∅
  have hcut (i : Edge G) (hi : i ∈ K) : G.edgeCut (G.installed Q) (U i) = {i} := by
    simp only [U, dite_eq_left (hK hi)]
    exact (tree_fundamental_cut G Q hQ i (hK hi)).choose_spec
  have hpath (i : Edge G) (hi : i ∈ K) (e : Fin G.m) :
      i ∈ G.treePath Q (G.link e) ↔ e ∈ G.cutLinks (U i) := by
    rw [Instance.treePath, mem_filter, cutLinks_mem_crosses]
    constructor
    · rintro ⟨_, W, hW, hC⟩
      exact (same_cut_crosses G _ hQ.1 W (U i) (hC.trans (hcut i hi).symm) _).mp hW
    · intro he
      exact ⟨hK hi, U i, he, hcut i hi⟩
  have heq (e : Fin G.m) : K.filter (fun i => e ∈ G.cutLinks (U i)) =
      G.treePath Q (G.link e) ∩ K := by
    ext i
    by_cases hi : i ∈ K
    · simp [hi,hpath i hi]
    · simp [hi]
  simpa only [heq] using installed_bridge_half_rows G x hx Q K hK U hcut

theorem tree_three_edge_bunch (G : Instance) (x : Point G) (hx : G.HalfFeasible x)
    (Q : Purchase G) (hQ : G.CompletesTree Q) (K : Finset (Edge G))
    (hK : K ⊆ G.installed Q) (h3 : K.card = 3)
    (hbunch : ∀ v w, ¬ K ⊆ G.treePath Q (v, w)) :
    2 ≤ G.mass x ((Finset.univ \ Q).filter fun e =>
      (G.treePath Q (G.link e) ∩ K).Nonempty) := by
  classical
  have ht := tree_odd_set G x hx Q hQ K hK (by rw [h3]; exact ⟨1, rfl⟩)
  have hcoef (e : Fin G.m) :
      (((G.treePath Q (G.link e) ∩ K).card + 1) / 2 : ℕ) =
        if (G.treePath Q (G.link e) ∩ K).Nonempty then 1 else 0 := by
    have hss : G.treePath Q (G.link e) ∩ K ⊂ K := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, ?_⟩
      intro he
      apply hbunch (G.link e).1 (G.link e).2
      rw [← Prod.mk.eta (p := G.link e), ← he]
      exact inter_subset_left
    have hn := card_lt_card hss
    rw [h3] at hn
    split
    · have := card_pos.mpr ‹(G.treePath Q (G.link e) ∩ K).Nonempty›
      omega
    · have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
        ‹¬(G.treePath Q (G.link e) ∩ K).Nonempty›)
      omega
  simpa [h3, hcoef, Instance.mass, sum_filter, ite_mul] using ht

/-! ### Spanning the free components with supported connectors -/

private theorem edgeCut_compl (G : Instance) (E : Finset (Edge G)) (U : Shore G) :
    G.edgeCut E (univ \ U) = G.edgeCut E U := by
  classical
  ext e
  rw [Instance.edgeCut, Instance.edgeCut, mem_filter, mem_filter, crosses_compl]

private theorem cut_disconnects (G : Instance) (E : Finset (Edge G)) (U : Shore G)
    (h : G.edgeCut E U = ∅) (p : Fin G.n × Fin G.n) (hp : G.crosses U p) :
    ¬ G.linkedByCuts E 1 p.1 p.2 := by
  intro hc
  rcases hp with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have hl := hc U ha hb
    rw [h, card_empty] at hl
    omega
  · have hl := hc (univ \ U) (by simp [ha]) (by simp [hb])
    rw [edgeCut_compl, h, card_empty] at hl
    omega

private theorem link_refl (G : Instance) (E : Finset (Edge G)) (v : Fin G.n) :
    G.linkedByCuts E 1 v v := fun _ h hn => (hn h).elim

private theorem link_symm (G : Instance) (E : Finset (Edge G)) {a b : Fin G.n}
    (h : G.linkedByCuts E 1 a b) : G.linkedByCuts E 1 b a := by
  intro U hb ha
  simpa only [edgeCut_compl] using h (univ \ U) (by simp [ha]) (by simp [hb])

private theorem link_trans (G : Instance) (E : Finset (Edge G)) {a b c : Fin G.n}
    (h₁ : G.linkedByCuts E 1 a b) (h₂ : G.linkedByCuts E 1 b c) : G.linkedByCuts E 1 a c := by
  intro U ha hc
  by_cases hb : b ∈ U
  · exact h₂ U hb hc
  · exact h₁ U ha hb

private theorem link_mono (G : Instance) {E F : Finset (Edge G)} (h : E ⊆ F)
    {a b : Fin G.n} (hab : G.linkedByCuts E 1 a b) : G.linkedByCuts F 1 a b := by
  intro U ha hb
  exact (hab U ha hb).trans (card_le_card (filter_subset_filter _ h))

private theorem edge_links_ends (G : Instance) (E : Finset (Edge G)) (e : Edge G) (he : e ∈ E) :
    G.linkedByCuts E 1 (G.ends e).1 (G.ends e).2 := by
  intro U ha hb
  have : e ∈ G.edgeCut E U := mem_filter.mpr ⟨he, Or.inl ⟨ha, hb⟩⟩
  exact card_pos.mpr ⟨e, this⟩

private def edgeComponent (G : Instance) (E : Finset (Edge G)) (a : Fin G.n) : Shore G :=
  univ.filter (G.linkedByCuts E 1 a)

private def edgeComponents (G : Instance) (E : Finset (Edge G)) : Finset (Shore G) :=
  univ.image (edgeComponent G E)

private theorem mem_edgeComponent (G : Instance) (E : Finset (Edge G)) (a b : Fin G.n) :
    b ∈ edgeComponent G E a ↔ G.linkedByCuts E 1 a b := by
  simp [edgeComponent]

private theorem edgeComponent_eq_iff (G : Instance) (E : Finset (Edge G)) (a b : Fin G.n) :
    edgeComponent G E a = edgeComponent G E b ↔ G.linkedByCuts E 1 a b := by
  constructor
  · intro h
    exact (mem_edgeComponent G E a b).mp
      (h ▸ (mem_edgeComponent G E b b).mpr (link_refl G E b))
  · intro h
    ext v
    simp only [mem_edgeComponent]
    exact ⟨link_trans G E (link_symm G E h), link_trans G E h⟩

private theorem mem_edgeComponents_iff (G : Instance) (E : Finset (Edge G))
    (C : Shore G) (hC : C ∈ edgeComponents G E) (a : Fin G.n) :
    a ∈ C ↔ C = edgeComponent G E a := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp hC
  rw [mem_edgeComponent, edgeComponent_eq_iff]

private theorem edgeComponent_closed (G : Instance) (E : Finset (Edge G)) (a : Fin G.n) :
    G.edgeCut E (edgeComponent G E a) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hE, hcross⟩ := mem_filter.mp he
  have h := edge_links_ends G E e hE
  rcases hcross with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h₂ ((mem_edgeComponent G E a _).mpr (link_trans G E ((mem_edgeComponent G E a _).mp h₁) h))
  · exact h₂ ((mem_edgeComponent G E a _).mpr
      (link_trans G E ((mem_edgeComponent G E a _).mp h₁) (link_symm G E h)))

private theorem edgeComponent_subset_closed (G : Instance) (E : Finset (Edge G))
    (a : Fin G.n) (U : Shore G) (ha : a ∈ U) (hU : G.edgeCut E U = ∅) :
    edgeComponent G E a ⊆ U := by
  intro b hb
  by_contra hn
  have hh := (mem_edgeComponent G E a b).mp hb U ha hn
  rw [hU, card_empty] at hh
  exact (by decide : ¬ (1 : ℕ) ≤ 0) hh

private theorem empty_cut_iff (G : Instance) (E : Finset (Edge G)) (U : Shore G) :
    G.edgeCut E U = ∅ ↔ ∀ j ∈ E, ((G.ends j).1 ∈ U ↔ (G.ends j).2 ∈ U) := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h j hj
    have hn : ¬ G.crosses U (G.ends j) := fun hc => h j (mem_filter.mpr ⟨hj, hc⟩)
    exact ⟨fun ha => not_not.mp (fun hb => hn (Or.inl ⟨ha, hb⟩)),
      fun hb => not_not.mp (fun ha => hn (Or.inr ⟨hb, ha⟩))⟩
  · intro h j hj
    obtain ⟨hjE, hc⟩ := mem_filter.mp hj
    have hh := h j hjE
    exact hc.elim (fun h => h.2 (hh.mp h.1)) (fun h => h.2 (hh.mpr h.1))

private theorem count_components_insert (G : Instance) (E : Finset (Edge G)) (e : Edge G)
    (hsep : ¬ G.linkedByCuts E 1 (G.ends e).1 (G.ends e).2) :
    (edgeComponents G (insert e E)).card + 1 = (edgeComponents G E).card := by
  classical
  let a := (G.ends e).1
  let b := (G.ends e).2
  let F := insert e E
  let A := edgeComponent G E a
  let B := edgeComponent G E b
  let M := edgeComponents G E
  have hA : A ∈ M := mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hB : B ∈ M := mem_image.mpr ⟨b, mem_univ _, rfl⟩
  have ha : a ∈ A := (mem_edgeComponent G E a a).mpr (link_refl G E a)
  have hb : b ∈ B := (mem_edgeComponent G E b b).mpr (link_refl G E b)
  have hab : A ≠ B := fun h => hsep ((edgeComponent_eq_iff G E a b).mp h)
  have hf : G.linkedByCuts F 1 a b := edge_links_ends G F e (mem_insert_self _ _)
  have hmono (v : Fin G.n) : edgeComponent G E v ⊆ edgeComponent G F v := by
    intro w hw
    exact (mem_edgeComponent G F v w).mpr
      (link_mono G (subset_insert e E) ((mem_edgeComponent G E v w).mp hw))
  have hfAB : edgeComponent G F a = edgeComponent G F b := (edgeComponent_eq_iff G F a b).mpr hf
  have hmerged : edgeComponent G F a = A ∪ B := by
    apply Subset.antisymm
    · have hz : G.edgeCut F (A ∪ B) = ∅ := by
        apply (empty_cut_iff G F _).2
        intro j hj
        rcases mem_insert.mp hj with rfl | hjE
        · exact iff_of_true (mem_union_left _ ha) (mem_union_right _ hb)
        · simp only [mem_union]
          exact or_congr
            ((empty_cut_iff G E A).1 (edgeComponent_closed G E a) j hjE)
            ((empty_cut_iff G E B).1 (edgeComponent_closed G E b) j hjE)
      exact edgeComponent_subset_closed G F a _ (mem_union_left _ ha) hz
    · exact union_subset (hmono a) (hfAB ▸ hmono b)
  have hunmerged (v : Fin G.n) (h₁ : edgeComponent G E v ≠ A)
      (h₂ : edgeComponent G E v ≠ B) : edgeComponent G F v = edgeComponent G E v := by
    apply Subset.antisymm _ (hmono v)
    have hclosed : G.edgeCut F (edgeComponent G E v) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjF, hc⟩ := mem_filter.mp hj
      rcases mem_insert.mp hjF with rfl | hjE
      · have hm : edgeComponent G E v ∈ M := mem_image.mpr ⟨v, mem_univ _, rfl⟩
        have ha' : a ∉ edgeComponent G E v := fun h => h₁ ((mem_edgeComponents_iff G E _ hm a).mp h)
        have hb' : b ∉ edgeComponent G E v := fun h => h₂ ((mem_edgeComponents_iff G E _ hm b).mp h)
        exact hc.elim (fun h => ha' h.1) (fun h => hb' h.1)
      · have hm : j ∈ G.edgeCut E (edgeComponent G E v) := mem_filter.mpr ⟨hjE, hc⟩
        rw [edgeComponent_closed G E v] at hm
        exact notMem_empty j hm
    exact edgeComponent_subset_closed G F v _ ((mem_edgeComponent G E v v).mpr (link_refl G E v)) hclosed
  have hnew (v : Fin G.n) (h : edgeComponent G E v = A ∨ edgeComponent G E v = B) :
      edgeComponent G F v = A ∪ B := by
    rcases h with h | h
    · have heq := (edgeComponent_eq_iff G E v a).mp h
      exact ((edgeComponent_eq_iff G F v a).mpr (link_mono G (subset_insert e E) heq)).trans hmerged
    · have heq := (edgeComponent_eq_iff G E v b).mp h
      exact ((edgeComponent_eq_iff G F v b).mpr (link_mono G (subset_insert e E) heq)).trans
        (hfAB.symm.trans hmerged)
  have hclasses : edgeComponents G F = insert (A ∪ B) ((M.erase A).erase B) := by
    ext C
    constructor
    · intro hC
      obtain ⟨v, _, rfl⟩ := mem_image.mp hC
      by_cases h : edgeComponent G E v = A ∨ edgeComponent G E v = B
      · exact mem_insert.mpr (Or.inl (hnew v h))
      · have h₁ : edgeComponent G E v ≠ A := fun hh => h (Or.inl hh)
        have h₂ : edgeComponent G E v ≠ B := fun hh => h (Or.inr hh)
        rw [hunmerged v h₁ h₂]
        exact mem_insert_of_mem (mem_erase.mpr ⟨h₂, mem_erase.mpr
          ⟨h₁, mem_image.mpr ⟨v, mem_univ _, rfl⟩⟩⟩)
    · intro hC
      rcases mem_insert.mp hC with rfl | hC
      · exact mem_image.mpr ⟨a, mem_univ _, hmerged⟩
      · obtain ⟨h₂, h₁, hC⟩ := mem_erase.mp hC |>.imp_right mem_erase.mp
        obtain ⟨v, _, rfl⟩ := mem_image.mp hC
        exact mem_image.mpr ⟨v, mem_univ _, hunmerged v h₁ h₂⟩
  have hnot : A ∪ B ∉ (M.erase A).erase B := by
    intro h
    have hm := (mem_erase.mp (mem_erase.mp h).2).2
    have h₁ := (mem_edgeComponents_iff G E _ hm a).mp (mem_union_left _ ha)
    have h₂ := (mem_edgeComponents_iff G E _ hm b).mp (mem_union_right _ hb)
    exact hab (h₁.symm.trans h₂)
  change (edgeComponents G F).card + 1 = M.card
  rw [hclasses, card_insert_of_notMem hnot, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hB⟩),
    card_erase_of_mem hA]
  have hpos := card_pos.mpr (show (M.erase A).Nonempty from ⟨B, mem_erase.mpr ⟨hab.symm, hB⟩⟩)
  rw [card_erase_of_mem hA] at hpos
  omega

private theorem count_components_empty (G : Instance) :
    (edgeComponents G ∅).card = G.n := by
  have heq (v : Fin G.n) : edgeComponent G ∅ v = {v} := by
    ext w
    rw [mem_edgeComponent, mem_singleton]
    constructor
    · intro h
      by_contra hn
      have hh := h {v} (mem_singleton_self _) (by simpa using hn)
      simp [Instance.edgeCut] at hh
    · intro hw
      subst w
      exact link_refl G ∅ v
  unfold edgeComponents
  rw [funext heq, card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]

private theorem count_forest_components (G : Instance) (S : Finset (Fin G.f)) :
    S.card + (edgeComponents G (S.map Function.Embedding.inl)).card = G.n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using count_components_empty G
  | @insert i S hi ih =>
    obtain ⟨U, hU⟩ := G.forest i
    let E : Finset (Edge G) := S.map Function.Embedding.inl
    have hz : G.edgeCut E U = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heE, hcross⟩ := mem_filter.mp he
      obtain ⟨j, hj, rfl⟩ := mem_map.mp heE
      exact hi ((hU j).mp hcross ▸ hj)
    have hsep := cut_disconnects G E U hz (G.free i) ((hU i).mpr rfl)
    have hcount := count_components_insert G E (Sum.inl i) hsep
    rw [card_insert_of_notMem hi, map_insert]
    change S.card + 1 + (edgeComponents G (insert (Sum.inl i) E)).card = G.n
    change S.card + (edgeComponents G E).card = G.n at ih
    omega

private theorem freeComponents_eq (G : Instance) :
    edgeComponents G (G.installed ∅) = G.components := by
  classical
  unfold edgeComponents Instance.components
  apply congrArg (fun f : Fin G.n → Shore G => univ.image f)
  funext a
  ext b
  simp only [mem_edgeComponent, mem_filter, mem_univ, true_and]
  unfold Instance.linkedByCuts Instance.freeConnected
  simp [edgeCut_installed, ← card_pos]

private theorem count_connected_components (G : Instance) (E : Finset (Edge G))
    (h : G.Connected E) : (edgeComponents G E).card = 1 := by
  have hall (v : Fin G.n) : edgeComponent G E v = univ := by
    apply eq_univ_of_forall
    intro w
    apply (mem_edgeComponent G E v w).mpr
    intro U hv hw
    exact card_pos.mpr (h U ⟨⟨v, hv⟩, fun hU => hw (hU ▸ mem_univ _)⟩)
  have hset : edgeComponents G E = {univ} := by
    ext C
    rw [mem_singleton]
    constructor
    · intro hC
      obtain ⟨v, _, rfl⟩ := mem_image.mp hC
      exact hall v
    · rintro rfl
      let v : Fin G.n := ⟨0, by have := G.two_vertices; omega⟩
      exact mem_image.mpr ⟨v, mem_univ _, hall v⟩
  rw [hset, card_singleton]

private theorem installed_insert (G : Instance) (Q : Purchase G) (e : Fin G.m) :
    G.installed (insert e Q) = insert (Sum.inr e) (G.installed Q) := by
  ext (i | j) <;> simp [Instance.installed]

theorem supported_connectors (G : Instance) (x : Point G) (hx : G.BaseFeasible x) :
    ∃ Q : Purchase G, G.CompletesTree Q ∧ Q.card + 1 = G.components.card ∧
      ∀ e ∈ Q, e ∈ G.external ∧ 0 < x e := by
  classical
  let good (Q : Purchase G) : Prop :=
    (∀ e ∈ Q, e ∈ G.external ∧ 0 < x e) ∧
      G.f + Q.card + (edgeComponents G (G.installed Q)).card = G.n
  let choices : Finset (Purchase G) := univ.filter good
  have hfree : G.f + G.components.card = G.n := by
    have hh := count_forest_components G univ
    rw [card_univ, Fintype.card_fin] at hh
    have he : (univ : Finset (Fin G.f)).map Function.Embedding.inl = G.installed ∅ := by
      ext (i | j) <;> simp [Instance.installed]
    rwa [he, freeComponents_eq] at hh
  have hchoices : choices.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [choices, good, freeComponents_eq, hfree]
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image choices Finset.card hchoices
  have ⟨hsupp, hcount⟩ := (mem_filter.mp hQ).2
  have hconn : G.Connected (G.installed Q) := by
    by_contra hn
    simp only [Instance.Connected, not_forall, not_nonempty_iff_eq_empty] at hn
    obtain ⟨U, hU, hzero⟩ := hn
    have hdisj : (G.cutFree U).disjSum (G.cutLinks U ∩ Q) = ∅ := by
      simpa only [edgeCut_installed] using hzero
    have hfreeU : G.cutFree U = ∅ := by
      ext i
      have hh : Sum.inl i ∈ (G.cutFree U).disjSum (G.cutLinks U ∩ Q) ↔ False := by
        rw [hdisj]
        simp
      simpa using hh
    have hpaidU : G.cutLinks U ∩ Q = ∅ := by
      ext i
      have hh : Sum.inr i ∈ (G.cutFree U).disjSum (G.cutLinks U ∩ Q) ↔ False := by
        rw [hdisj]
        simp
      simpa using hh
    have hc := base_cut G x hx U hU
    simp only [hfreeU, card_empty, Nat.cast_zero, zero_add] at hc
    obtain ⟨i, hi, hix⟩ : ∃ i ∈ G.cutLinks U, 0 < x i := by
      by_contra! hh
      have hn : G.mass x (G.cutLinks U) ≤ 0 := sum_nonpos hh
      linarith
    have hiQ : i ∉ Q := fun h =>
      notMem_empty i (hpaidU ▸ mem_inter.mpr ⟨hi, h⟩)
    have hicross := (cutLinks_mem_crosses G U i).mp hi
    have hsep := cut_disconnects G (G.installed Q) U hzero (G.link i) hicross
    have hiext : i ∈ G.external := by
      rw [Instance.external, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro hh
      rcases hicross with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · simpa [hfreeU] using hh U ha hb
      · simpa [hfreeU] using (freeConnected_symm G hh) U hb ha
    have hstep := count_components_insert G (G.installed Q) (Sum.inr i) hsep
    rw [← installed_insert] at hstep
    have hnew : insert i Q ∈ choices := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, ?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · exact ⟨hiext, hix⟩
        · exact hsupp e he
      · rw [card_insert_of_notMem hiQ]
        omega
    have hle := hmax _ hnew
    rw [card_insert_of_notMem hiQ] at hle
    omega
  rw [count_connected_components G _ hconn] at hcount
  exact ⟨Q, ⟨hconn, hcount⟩, by omega, hsupp⟩

section QuotientPaths

open SimpleGraph SimpleGraph.Walk

/-- Truncate a simple path at its first vertex in a target set. -/
private theorem path_first_vertex_in {V : Type} {H : SimpleGraph V} (U : Set V) {a b : V} (p : SimpleGraph.Walk H a b)
    (hp : p.IsPath) (hb : b ∈ U) :
    ∃ c ∈ U, ∃ q : SimpleGraph.Walk H a c, q.IsPath ∧
      (∀ v ∈ q.support, v ∈ U → v = c) ∧ List.Subset (support q) (support p) := by
  classical
  induction p with
  | nil =>
    exact ⟨_,hb,.nil,SimpleGraph.Walk.IsPath.nil,by simp,by intro v hv; simp_all⟩
  | @cons a d b h p ih =>
    by_cases ha : a ∈ U
    · exact ⟨a,ha,.nil,SimpleGraph.Walk.IsPath.nil,by simp,by intro v hv; simp_all⟩
    · obtain ⟨htail,havoid⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
      obtain ⟨c,hc,q,hq,hfirst,hsub⟩ := ih htail hb
      refine ⟨c,hc,.cons h q,(SimpleGraph.Walk.cons_isPath_iff h q).mpr
        ⟨hq,fun he => havoid (hsub he)⟩,?_,?_⟩
      · intro v hv hvU
        rcases List.mem_cons.mp hv with he | hv
        · exact (ha (he ▸ hvU)).elim
        · exact hfirst v hv hvU
      · intro v hv
        rcases List.mem_cons.mp hv with he | hv
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons.mpr (Or.inr (hsub hv))

/-- Concatenate paths whose only possible common vertex is their junction. -/
private theorem path_append_of_meets_only_at {V : Type} {H : SimpleGraph V} {a b c : V} {p : SimpleGraph.Walk H a b} {q : SimpleGraph.Walk H b c}
    (hp : p.IsPath) (hq : q.IsPath) (hmeet : ∀ v ∈ support p, v ∈ support q → v = b) :
    (p.append q).IsPath := by
  apply (SimpleGraph.Walk.isPath_append p q).mpr
  refine ⟨hp,hq.tail,List.disjoint_left.mpr ?_⟩
  intro v hv hvt
  have hvq : v ∈ q.support := List.mem_of_mem_tail hvt
  have he := hmeet v hv hvq
  subst v
  have hn := hq.support_nodup
  rw [← SimpleGraph.Walk.cons_tail_support q] at hn
  exact (List.nodup_cons.mp hn).1 hvt

private theorem path_prefix_support {V : Type} {H : SimpleGraph V} {a b c : V} (p : SimpleGraph.Walk H a b) [DecidableEq V] (hc : c ∈ p.support) :
    List.Subset (support (p.takeUntil c hc)) (support p) :=
  (p.support_takeUntil_prefix_support hc).subset

private theorem path_suffix_support {V : Type} {H : SimpleGraph V} {a b c : V} (p : SimpleGraph.Walk H a b) [DecidableEq V] (hc : c ∈ p.support) :
    List.Subset (support (p.dropUntil c hc)) (support p) :=
  (p.support_dropUntil_suffix_support hc).subset

end QuotientPaths

end

end BoundedWeights.ExactLP
