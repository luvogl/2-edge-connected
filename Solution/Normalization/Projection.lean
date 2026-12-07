module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Normalization.Cuts
import Solution.Relaxation.IntegralPoints

/-! Exchange omitted edge labels for retained labels without increasing the price. -/

public section
noncomputable section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights.Graph.Reduction

variable {G N : Graph} (R : Reduction G N)

private def projectedCutsFeasible (A : Edges G) : Prop :=
  ∀ S, N.proper S → 2 ≤ (G.cut A (R.pullback S)).card

private def omitted (A : Edges G) : Edges G := by
  classical
  exact A.filter fun e => R.vertex (G.ends e).1 ≠ R.vertex (G.ends e).2 ∧ e ∉ univ.image R.edge

private lemma mem_omitted {A : Edges G} {e : E G} : e ∈ R.omitted A ↔
    e ∈ A ∧ R.vertex (G.ends e).1 ≠ R.vertex (G.ends e).2 ∧ e ∉ univ.image R.edge := by
  classical
  exact mem_filter

private lemma crossing_of_bank (hr : R.valid G) {i : E N} {e : E G}
    (hi : i ∈ N.bank (R.vertex (G.ends e).1) (R.vertex (G.ends e).2)) (S : Shore N) :
    (¬ ((G.ends (R.edge i)).1 ∈ R.pullback S ↔ (G.ends (R.edge i)).2 ∈ R.pullback S)) ↔
      (¬ ((G.ends e).1 ∈ R.pullback S ↔ (G.ends e).2 ∈ R.pullback S)) := by
  classical
  rw [edge_crossing R hr i]
  simp only [mem_pullback]
  obtain ⟨_, hi⟩ := mem_filter.mp hi
  rcases hi with h | h
  · simp [h]
  · simp only [h, iff_comm]

private lemma price_mono {A B : Edges G} (h : A ⊆ B) : G.price A ≤ G.price B :=
  sum_le_sum_of_subset_of_nonneg h (fun e _ _ => G.nonneg e)

private lemma replace_edge {A : Edges G} (hA : R.projectedCutsFeasible A) {e f : E G}
    (he : e ∈ A) (hf : f ∉ A) (hcost : G.c f ≤ G.c e)
    (hbank : ∀ S : Shore N,
      (¬ ((G.ends f).1 ∈ R.pullback S ↔ (G.ends f).2 ∈ R.pullback S)) ↔
      (¬ ((G.ends e).1 ∈ R.pullback S ↔ (G.ends e).2 ∈ R.pullback S))) :
    R.projectedCutsFeasible (insert f (A.erase e)) ∧ G.price (insert f (A.erase e)) ≤ G.price A := by
  classical
  constructor
  · intro S hS
    let T := R.pullback S
    have hcard' := hA S hS
    by_cases hcross : ¬ ((G.ends e).1 ∈ T ↔ (G.ends e).2 ∈ T)
    · have hef : e ∈ G.cut A T := (mem_cut_iff G _ _ _).mpr ⟨he,hcross⟩
      have hfcross : ¬ ((G.ends f).1 ∈ T ↔ (G.ends f).2 ∈ T) := (hbank S).mpr hcross
      rw [cut_insert, ite_eq_left hfcross, cut_erase, card_insert_of_notMem, card_erase_of_mem hef]
      · have hp : 0 < (G.cut A T).card := card_pos.mpr ⟨e,hef⟩
        exact (Nat.sub_add_cancel hp) ▸ hcard'
      · intro h
        exact hf ((mem_cut_iff G _ _ _).mp (mem_of_mem_erase h)).1
    · have hne : e ∉ G.cut A T := fun h => hcross ((mem_cut_iff G _ _ _).mp h).2
      have hh : (G.cut (A.erase e) T).card = (G.cut A T).card := by rw [cut_erase, erase_eq_of_notMem hne]
      have hm := card_le_card (cut_mono G (subset_insert f (A.erase e)) T)
      exact (hcard'.trans_eq hh.symm).trans hm
  · have hf' : f ∉ A.erase e := fun hm => hf (mem_of_mem_erase hm)
    have his : insert e (A.erase e) = A := insert_erase he
    unfold price
    rw [sum_insert hf']
    conv_rhs => rw [← his, sum_insert (notMem_erase e A)]
    exact add_le_add_left hcost _

private lemma erase_if_two_choices {A : Edges G} (hA : R.projectedCutsFeasible A) {e f g : E G}
    (hf : f ∈ A.erase e) (hg : g ∈ A.erase e) (hfg : f ≠ g)
    (hbank : ∀ S : Shore N,
      (¬ ((G.ends e).1 ∈ R.pullback S ↔ (G.ends e).2 ∈ R.pullback S)) →
      (¬ ((G.ends f).1 ∈ R.pullback S ↔ (G.ends f).2 ∈ R.pullback S)) ∧
      (¬ ((G.ends g).1 ∈ R.pullback S ↔ (G.ends g).2 ∈ R.pullback S))) :
    R.projectedCutsFeasible (A.erase e) := by
  classical
  intro S hS
  by_cases he : e ∈ G.cut A (R.pullback S)
  · obtain ⟨hf', hg'⟩ := hbank S ((mem_cut_iff G _ _ _).mp he).2
    have hsub : ({f,g} : Edges G) ⊆ G.cut (A.erase e) (R.pullback S) :=
      insert_subset ((mem_cut_iff G _ _ _).mpr ⟨hf,hf'⟩)
        (singleton_subset_iff.mpr ((mem_cut_iff G _ _ _).mpr ⟨hg,hg'⟩))
    simpa only [card_pair hfg] using card_le_card hsub
  · rw [cut_erase, erase_eq_of_notMem he]
    exact hA S hS

private lemma obtainable_no_omissions (hr : R.valid G) (A : Edges G) (hA : R.projectedCutsFeasible A) :
    ∃ B : Edges G, R.projectedCutsFeasible B ∧ G.price B ≤ G.price A ∧ R.omitted B = ∅ := by
  classical
  let candidates := (univ : Finset (Edges G)).filter fun B => R.projectedCutsFeasible B ∧ G.price B ≤ G.price A
  have hn : A ∈ candidates := mem_filter.mpr ⟨mem_univ _, hA, le_rfl⟩
  obtain ⟨B, hB, hmin⟩ := exists_min_image candidates (fun B => (R.omitted B).card) ⟨A, hn⟩
  obtain ⟨_, hb, hcost⟩ := mem_filter.mp hB
  refine ⟨B, hb, hcost, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨heB, hne, heI⟩ := (mem_omitted R).mp he
  obtain ⟨i, j, hij, hi, hj, hci, hcj⟩ := hr.2.2.2.2.2 e hne heI
  have hself (i : E N) : R.edge i ≠ e := fun heq => heI (heq ▸ mem_image_of_mem _ (mem_univ i))
  suffices hex : ∃ D, R.projectedCutsFeasible D ∧ G.price D ≤ G.price B ∧
      R.omitted D ⊆ (R.omitted B).erase e by
    obtain ⟨D, hd, hp, hs⟩ := hex
    have hD : D ∈ candidates := mem_filter.mpr ⟨mem_univ _, hd, hp.trans hcost⟩
    exact (Nat.not_lt_of_ge (hmin D hD)) ((card_le_card hs).trans_lt (card_lt_card (erase_ssubset he)))
  have hreplace (a : E N) (ha : R.edge a ∉ B) (hc : G.c (R.edge a) ≤ G.c e)
      (hbank : a ∈ N.bank (R.vertex (G.ends e).1) (R.vertex (G.ends e).2)) :
      ∃ D, R.projectedCutsFeasible D ∧ G.price D ≤ G.price B ∧ R.omitted D ⊆ (R.omitted B).erase e := by
    refine ⟨insert (R.edge a) (B.erase e), (replace_edge R hb heB ha hc (crossing_of_bank R hr hbank)).1,
      (replace_edge R hb heB ha hc (crossing_of_bank R hr hbank)).2, ?_⟩
    intro f hf
    obtain ⟨hf', hcross, hnot⟩ := (mem_omitted R).mp hf
    have hfA : f ∈ B.erase e := (mem_insert.mp hf').resolve_left fun heq =>
      hnot (heq.symm ▸ mem_image_of_mem _ (mem_univ a))
    obtain ⟨hne, hmem⟩ := mem_erase.mp hfA
    exact mem_erase.mpr ⟨hne, (mem_omitted R).mpr ⟨hmem,hcross,hnot⟩⟩
  by_cases hiB : R.edge i ∈ B
  · by_cases hjB : R.edge j ∈ B
    · have hBi := mem_erase.mpr ⟨hself i,hiB⟩
      have hBj := mem_erase.mpr ⟨hself j,hjB⟩
      have hd := erase_if_two_choices R hb hBi hBj (fun hh => hij (hr.2.1 hh)) fun S hs =>
        ⟨(crossing_of_bank R hr hi S).mpr hs, (crossing_of_bank R hr hj S).mpr hs⟩
      refine ⟨B.erase e, hd, price_mono (erase_subset _ _), ?_⟩
      intro f hf
      obtain ⟨hf, hcross, hnot⟩ := (mem_omitted R).mp hf
      obtain ⟨hne, hmem⟩ := mem_erase.mp hf
      exact mem_erase.mpr ⟨hne, (mem_omitted R).mpr ⟨hmem,hcross,hnot⟩⟩
    · exact hreplace j hjB hcj hj
  · exact hreplace i hiB hci hi

/-- A feasible original edge set has a normalized purchase costing at most its scaled price. -/
lemma feasible_project (hr : R.valid G) {A : Edges G} (hA : G.feasible A) :
    ∃ P, N.purchase P ∧ N.price P ≤ R.scale * G.price A := by
  classical
  obtain ⟨B, hB, hprice, hclean⟩ := obtainable_no_omissions R hr A fun S hS => hA _ (pullback_proper R hr hS)
  let P := (univ : Edges N).filter fun e => R.edge e ∈ B
  have hPB : P.image R.edge ⊆ B := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hf).2
  have hfP : N.feasible P := by
    intro S hS
    have hsub : G.cut B (R.pullback S) ⊆ G.cut (P.image R.edge) (R.pullback S) := by
      intro e he
      obtain ⟨heB, hecross⟩ := (mem_cut_iff G _ _ _).mp he
      have hc : R.vertex (G.ends e).1 ≠ R.vertex (G.ends e).2 := by
        intro heq
        apply hecross
        simp [mem_pullback, heq]
      have hi : e ∈ (univ : Edges N).image R.edge := by
        by_contra h
        have ho := (mem_omitted R).mpr ⟨heB,hc,h⟩
        rw [hclean] at ho
        exact notMem_empty _ ho
      obtain ⟨f, _, rfl⟩ := mem_image.mp hi
      exact (mem_cut_iff G _ _ _).mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,heB⟩), hecross⟩
    have hh := card_le_card hsub
    rw [← cut_image R hr, card_image_of_injective _ hr.2.1] at hh
    exact (hB S hS).trans hh
  have hcost : N.price P ≤ R.scale * G.price A := by
    rw [price_image R hr]
    exact mul_le_mul_of_nonneg_left ((price_mono hPB).trans hprice) hr.2.2.1.le
  have hcover : P ⊆ N.free ∪ (P ∩ N.links) := by
    intro f hf
    by_cases he : f ∈ N.free
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_inter.mpr ⟨hf,mem_sdiff.mpr ⟨mem_univ _,he⟩⟩)
  exact ⟨P ∩ N.links, ⟨inter_subset_right, feasible_mono N hcover hfP⟩, (price_mono inter_subset_left).trans hcost⟩

end BoundedWeights.Graph.Reduction
