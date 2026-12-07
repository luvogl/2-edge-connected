module

public import Solution.Paths.QuotientEars
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Realize an ear with one link per step and retain a small core of each block. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private def quotientInclusion {X Y : Edges G} (h : X ⊆ Y) :
    G.quotientGraph X →g G.quotientGraph Y :=
  ⟨id,fun ⟨hn,e,he,b,h₁,h₂⟩ => ⟨hn,e,h he,b,h₁,h₂⟩⟩

private lemma map_quotient_support {X Y : Edges G} (h : X ⊆ Y) {a b : Shore G}
    (p : (G.quotientGraph X).Walk a b) : (p.map (quotientInclusion G h)).support = p.support := by
  simp [SimpleGraph.Walk.support_map, quotientInclusion]

private lemma realize_quotient_walk {X : Edges G} {a b : Shore G}
    (p : (G.quotientGraph X).Walk a b) :
    ∃ Y ⊆ X, Y.card ≤ p.length ∧
      ∃ q : (G.quotientGraph Y).Walk a b, q.support = p.support := by
  classical
  induction p with
  | nil => exact ⟨∅,empty_subset _,by simp,.nil,rfl⟩
  | @cons a z b h p ih =>
    obtain ⟨Y,hY,hcard,q,hq⟩ := ih
    obtain ⟨hn,e,he,d,h₁,h₂⟩ := h
    have hadj : (G.quotientGraph (insert e Y)).Adj a z :=
      ⟨hn,e,mem_insert_self _ _,d,h₁,h₂⟩
    let Q : (G.quotientGraph (insert e Y)).Walk z b := q.map (quotientInclusion G (subset_insert e Y))
    refine ⟨insert e Y,insert_subset he hY, ?_,.cons hadj Q,?_⟩
    · calc
        _ ≤ Y.card + 1 := card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right hcard 1
    · change a :: Q.support = a :: p.support
      rw [show Q.support = q.support from map_quotient_support G _ q,hq]

private lemma start_notMem_tail {X : Edges G} {a b : Shore G} {p : (G.quotientGraph X).Walk a b}
    (hp : p.IsPath) : a ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support,List.nodup_cons] at h
  exact h.1

lemma extend_block_core_along_ear {X Y : Edges G} {B S : Groups G}
    (hY : G.qBlockCore Y S) (hSB : S ⊆ B) (hYX : Y ⊆ X)
    {a b : Shore G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (p : (G.quotientGraph X).Walk a b) (hp : p.IsPath) (hlen : 1 < p.length)
    (hpB : ∀ w ∈ p.support, w ∈ B) (hpS : p.support.toFinset ∩ S = {a,b}) :
    ∃ S' ⊆ B, S ⊂ S' ∧ ∃ Y' ⊆ X, Y ⊆ Y' ∧ G.qBlockCore Y' S' ∧
      Y'.card ≤ Y.card + 2*(S'.card-S.card) := by
  classical
  obtain ⟨A,hAX,hcard,q,hq⟩ := realize_quotient_walk G p
  let Y' := Y ∪ A
  let P : (G.quotientGraph Y').Walk a b := q.map (quotientInclusion G (subset_union_right : A ⊆ Y'))
  obtain ⟨r,hr,hrS⟩ := exists_quotient_path G hY.2.1 hb ha
  let R : (G.quotientGraph Y').Walk b a := r.map (quotientInclusion G (subset_union_left : Y ⊆ Y'))
  have hPs : P.support = p.support := (map_quotient_support G _ q).trans hq
  have hRs : R.support = r.support := map_quotient_support G _ r
  have hP : P.IsPath := by rwa [SimpleGraph.Walk.isPath_def,hPs,← SimpleGraph.Walk.isPath_def]
  have hR : R.IsPath := by rwa [SimpleGraph.Walk.isPath_def,hRs,← SimpleGraph.Walk.isPath_def]
  have hlenP : P.length = p.length := by
    have heq := congrArg List.length hPs
    simpa using heq
  have hdisj : P.support.tail.Disjoint R.support.tail := by
    intro v hvP hvR
    have hvS := hrS v (hRs ▸ List.mem_of_mem_tail hvR)
    have hvp : v ∈ p.support := hPs ▸ List.mem_of_mem_tail hvP
    have hv : v ∈ ({a,b} : Groups G) := hpS ▸ mem_inter.mpr ⟨List.mem_toFinset.mpr hvp,hvS⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact (start_notMem_tail G hP) hvP
    · have hvb := mem_singleton.mp hv
      exact (start_notMem_tail G hR) (hvb ▸ hvR)
  have hcycle := hP.isCycle_append hR hdisj (Or.inl (hlenP.symm ▸ hlen))
  let C := (P.append R).support.toFinset
  let S' := S ∪ p.support.toFinset
  have hC : S ∪ C = S' := by
    ext v
    simp only [S',C,mem_union,List.mem_toFinset]
    rw [SimpleGraph.Walk.mem_support_append_iff,hPs,hRs]
    exact ⟨fun h => h.elim Or.inl (fun h => h.elim Or.inr (fun hm => Or.inl (hrS v hm))),
      fun h => h.elim Or.inl (fun hm => Or.inr (Or.inl hm))⟩
  have hinter : 2 ≤ (S ∩ C).card := by
    have hpair : ({a,b} : Groups G) ⊆ S ∩ C := by
      intro v hv
      have hmem (w : Shore G) (hw : w ∈ S) (hwP : w ∈ P.support) : w ∈ S ∩ C :=
        mem_inter.mpr ⟨hw,List.mem_toFinset.mpr (SimpleGraph.Walk.support_subset_support_append_left _ _ hwP)⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact hmem _ ha P.start_mem_support
      · rw [mem_singleton.mp hv]
        exact hmem b hb P.end_mem_support
    simpa [card_pair hab] using card_le_card hpair
  have hcore : G.qBlockCore Y' S' := by
    rw [← hC]
    have hY' : G.qBlockCore Y' S :=
      ⟨hY.1,qConnected_mono G subset_union_left hY.2.1,
        fun v hv => qConnected_mono G subset_union_left (hY.2.2 v hv)⟩
    exact qBlockCore_union G hY' (cycle_block_core G (P.append R) hcycle) hinter
  have hS' : S' ⊆ B := union_subset hSB (fun w hw => hpB w (List.mem_toFinset.mp hw))
  have hsize := card_union_add_card_inter S p.support.toFinset
  rw [inter_comm, hpS, card_pair hab, List.toFinset_card_of_nodup hp.support_nodup,
    SimpleGraph.Walk.length_support] at hsize
  change S'.card + 2 = S.card + (p.length + 1) at hsize
  have hss : S ⊂ S' :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,fun he => by rw [← he] at hsize; omega⟩
  refine ⟨S',hS',hss,Y',union_subset hYX hAX,subset_union_left,hcore,?_⟩
  have hbound : Y'.card ≤ Y.card + p.length := (card_union_le _ _).trans (Nat.add_le_add_left hcard _)
  omega

/-- A block has a small spanning core containing any specified link of the block. -/
theorem exists_sparse_block_core {X : Edges G} {B : Groups G} (hB : G.qBlockCore X B)
    {e : E G} (he : e ∈ X) {a b : Shore G} (ha : a ∈ B) (hb : b ∈ B)
    (hab : a ≠ b) (hd : ∃ d : Bool, (G.arcEnds (e,d)).1 ∈ a ∧ (G.arcEnds (e,d)).2 ∈ b) :
    ∃ Y ⊆ X, e ∈ Y ∧ G.qBlockCore Y B ∧ Y.card ≤ 2*B.card-3 := by
  classical
  let feasible (S : Groups G) : Prop :=
    ∃ Y ⊆ X, e ∈ Y ∧ G.qBlockCore Y S ∧ Y.card ≤ 2*S.card-3
  let domains := B.powerset.filter feasible
  have hpair : ({a,b} : Groups G) ∈ domains := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (singleton_subset_iff.mpr hb)),?_⟩
    obtain ⟨d,h₁,h₂⟩ := hd
    have h : G.adjacent {e} a b := ⟨hab,e,mem_singleton_self _,d,h₁,h₂⟩
    exact ⟨{e},singleton_subset_iff.mpr he,mem_singleton_self _,
      qBlockCore_pair G h,by simp [card_pair hab]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image domains card ⟨{a,b},hpair⟩
  obtain ⟨hSB',Y,hYX,heY,hY,hsize⟩ := mem_filter.mp hS
  have hSB := mem_powerset.mp hSB'
  by_cases hEq : S = B
  · exact ⟨Y,hYX,heY,hEq ▸ hY,hEq ▸ hsize⟩
  · obtain ⟨u,hu,v,hv,huv,p,hp,hlen,hpB,hpS⟩ :=
      exists_quotient_ear G hB (Finset.ssubset_iff_subset_ne.mpr ⟨hSB,hEq⟩) hY.1
    obtain ⟨S',hS'B,hSS',Y',hY'X,hYY',hY',hsize'⟩ :=
      extend_block_core_along_ear G hY hSB hYX hu hv huv p hp hlen hpB hpS
    have hlt := card_lt_card hSS'
    have hmin := hY.1
    have hm : S' ∈ domains := mem_filter.mpr
      ⟨mem_powerset.mpr hS'B,Y',hY'X,hYY' heY,hY',by omega⟩
    exact (not_lt_of_ge (hmax _ hm) hlt).elim

end BoundedWeights.Graph
