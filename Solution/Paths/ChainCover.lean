module

public import Model
public import Solution.Graph.ComponentEdges
public import Solution.Graph.PathOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Solution.Graph.Connectivity
import Solution.Graph.DegreeAccounting
import Solution.Graph.ForestPaths
import Solution.Paths.TerminalLinks

/-! Split each nontrivial path after every fixed number of terminal gaps. -/

public section
noncomputable section
open Finset
open Classical
attribute [local instance] propDecidable
open scoped BigOperators
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private lemma finite_index_interval_card (m a b : ℕ) :
    ((univ : Finset (Fin m)).filter (fun i => a ≤ i.val ∧ i.val ≤ b)).card ≤ b+1-a := by
  classical
  have hmap : (↑((univ : Finset (Fin m)).filter (fun i => a ≤ i.val ∧ i.val ≤ b)) : Set (Fin m)).MapsTo
      Fin.val (↑(Icc a b) : Set ℕ) := fun i hi => mem_Icc.mpr (mem_filter.mp hi).2
  exact (card_le_card_of_injOn Fin.val hmap Fin.val_injective.injOn).trans_eq (Nat.card_Icc a b)

private lemma terminal_of_path_end {P : Edges G} (hp : G.pathOutcome P) {u : V G}
    (h : G.degree P u = 1) : G.terminal u := by
  have hle := degree_mono G hp.1 u
  change 0 < 2 - G.degree G.free u
  omega

@[expose] def terminalRank (Q : Shore G) (rank : V G → ℕ) (u : V G) : ℕ :=
  ((G.terminals Q).filter fun v => rank v < rank u).card

@[expose] def componentPieces (P : Edges G) (Q : Shore G) (rank : V G → ℕ) (t : ℕ) : Finset (Edges G) :=
  (((G.terminals Q).product (G.terminals Q)).filter fun (u,v) =>
    let i := terminalRank G Q rank u
    let j := terminalRank G Q rank v
    i < j ∧ i % t = 0 ∧ j = min (i+t) ((G.terminals Q).card-1)).image (fun p => G.path P p.1 p.2)

lemma component_chains {P : Edges G} (hp : G.pathOutcome P) {Q : Shore G} (hQ : Q ∈ G.components P) {t : ℕ} (ht : 0 < t)
    (order : (G.componentEdges P Q).Nonempty → ComponentOrder G P Q) :
    ∃ C : Finset (Edges G), C.biUnion id = G.componentEdges P Q ∧
      (∀ D ∈ C, ∃ u v, u ≠ v ∧ G.terminal u ∧ G.terminal v ∧ D = G.path P u v ∧
        ((univ : Shore G).filter (fun w => G.terminal w ∧ G.onPath P D w)).card ≤ t+1) ∧
      (∀ D ∈ C, ∀ E ∈ C, D ≠ E → Disjoint D E) ∧ C.card ≤ 1 + (G.terminals Q).card/t ∧
      C = if h : (G.componentEdges P Q).Nonempty then componentPieces G P Q (order h).rank t else ∅ := by
  classical
  by_cases hQn : (G.componentEdges P Q).Nonempty
  · let o := order hQn
    let S := G.terminals Q
    let ranks := S.image o.rank
    have hS {u : V G} (hu : u ∈ S) : u ∈ Q ∧ G.terminal u := (mem_filter.mp hu)
    have hfirst : o.first ∈ S := mem_filter.mpr ⟨o.first_mem,terminal_of_path_end G hp o.first_degree⟩
    have hlast : o.last ∈ S := mem_filter.mpr ⟨o.last_mem,terminal_of_path_end G hp o.last_degree⟩
    have hcard : ranks.card = S.card :=
      card_image_of_injOn (fun _ hu _ hv h => o.rank_injective (hS hu).1 (hS hv).1 h)
    let n := ranks.card - 1
    have hm : 0 < ranks.card := card_pos.mpr ⟨_,mem_image_of_mem _ hfirst⟩
    let ord := ranks.orderIsoOfFin rfl
    let pos (i : Fin ranks.card) : ℕ := (ord i).val
    have hpos (i j : Fin ranks.card) : pos i ≤ pos j ↔ i.val ≤ j.val := ord.le_iff_le
    have hlt (i j : Fin ranks.card) : pos i < pos j ↔ i.val < j.val := ord.lt_iff_lt
    let vertex (i : Fin ranks.card) : V G := (mem_image.mp (ord i).property).choose
    have hv (i : Fin ranks.card) : vertex i ∈ S ∧ o.rank (vertex i) = pos i :=
      (mem_image.mp (ord i).property).choose_spec
    let index (w : V G) (hw : w ∈ S) := ord.symm ⟨o.rank w,mem_image_of_mem _ hw⟩
    have hindex (w : V G) (hw : w ∈ S) : pos (index w hw) = o.rank w :=
      congrArg Subtype.val (ord.apply_symm_apply _)
    have hIndexVertex (i : Fin ranks.card) : index (vertex i) (hv i).1 = i := by
      apply (ord.injective)
      apply Subtype.ext
      exact (hindex (vertex i) (hv i).1).trans (hv i).2
    have hVertexIndex (w : V G) (hw : w ∈ S) : vertex (index w hw) = w :=
      o.rank_injective (hS (hv _).1).1 (hS hw).1 ((hv _).2.trans (hindex w hw))
    have hRank (w : V G) (hw : w ∈ S) : terminalRank G Q o.rank w = (index w hw).val := by
      let earlier := S.filter (fun v => o.rank v < o.rank w)
      let m := (index w hw).val
      have hLt (i : Fin ranks.card) : o.rank (vertex i) < o.rank w ↔ i.val < m := by
        rw [(hv i).2,← hindex w hw,hlt]
      let e : Fin m ≃ earlier :=
        { toFun := fun i =>
            let j : Fin ranks.card := ⟨i.val,i.isLt.trans (index w hw).isLt⟩
            ⟨vertex j,mem_filter.mpr ⟨(hv j).1,(hLt j).mpr i.isLt⟩⟩
          invFun := fun v => ⟨(index v.val (mem_filter.mp v.property).1).val,by
            have hv' := (mem_filter.mp v.property).2
            rw [← hVertexIndex v.val (mem_filter.mp v.property).1] at hv'
            exact (hLt _).mp hv'⟩
          left_inv := fun i => by
            apply Fin.ext
            let j : Fin ranks.card := ⟨i.val,i.isLt.trans (index w hw).isLt⟩
            have h := congrArg (fun p : Fin ranks.card => p.val) (hIndexVertex j)
            exact h
          right_inv := fun v => Subtype.ext (hVertexIndex v.val (mem_filter.mp v.property).1) }
      simpa only [terminalRank,earlier,m,Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr e).symm
    let i₀ : Fin ranks.card := ⟨0,hm⟩
    let iₙ : Fin ranks.card := ⟨n,by dsimp [n]; omega⟩
    have hfirstpos : pos i₀ = 0 := by
      have h := (hpos i₀ (index o.first hfirst)).mpr (Nat.zero_le _)
      rw [hindex _ hfirst,o.first_rank] at h
      omega
    have hlastpos (w : V G) (hw : w ∈ Q) : o.rank w ≤ pos iₙ := by
      have hi := (index o.last hlast).isLt
      have hh := (hpos (index o.last hlast) iₙ).mpr (by dsimp [iₙ,n]; omega)
      rw [hindex _ hlast] at hh
      exact (o.last_rank w hw).trans hh
    let indices := (range (n/t+1)).filter (fun j => j*t < n)
    have hjn (j : indices) : j.val*t < n := (mem_filter.mp j.property).2
    let start (j : indices) : Fin ranks.card := ⟨j.val*t,by
      have h := hjn j
      dsimp [n] at h
      omega⟩
    let finish (j : indices) : Fin ranks.card := ⟨min ((j.val+1)*t) n,by
      have h := min_le_right ((j.val+1)*t) n
      dsimp [n] at h
      omega⟩
    have hidx (j : indices) : (start j).val < (finish j).val := by
      change j.val*t < min ((j.val+1)*t) n
      rw [lt_min_iff, Nat.add_mul,one_mul]
      exact ⟨Nat.lt_add_of_pos_right ht,hjn j⟩
    have hleft (j : indices) := (hS (hv (start j)).1).1
    have hright (j : indices) := (hS (hv (finish j)).1).1
    let piece (j : indices) := G.path P (vertex (start j)) (vertex (finish j))
    let C := indices.attach.image piece
    have hpiece (j : indices) (e : E G) : e ∈ piece j ↔ e ∈ G.componentEdges P Q ∧
        pos (start j) < max (o.rank (G.ends e).1) (o.rank (G.ends e).2) ∧
        max (o.rank (G.ends e).1) (o.rank (G.ends e).2) ≤ pos (finish j) := by
      have hi := (hpos (start j) (finish j)).mpr (hidx j).le
      have hi' : o.rank (vertex (start j)) ≤ o.rank (vertex (finish j)) := by
        rwa [(hv _).2,(hv _).2]
      simpa only [piece,(hv (start j)).2,(hv (finish j)).2] using
        o.mem_path_iff _ (hleft j) _ (hright j) hi' e
    have hpiece_cover : C.biUnion id = G.componentEdges P Q := by
      ext e
      constructor
      · intro he
        obtain ⟨D,hD,heD⟩ := mem_biUnion.mp he
        obtain ⟨j,_,rfl⟩ := mem_image.mp hD
        exact ((hpiece j e).mp heD).1
      · intro he
        let high := max (o.rank (G.ends e).1) (o.rank (G.ends e).2)
        have hfpos : 0 < high := by
          have ht := o.edge_step e he
          change _ = high at ht
          omega
        have hhigh : high ≤ pos iₙ := by
          obtain ⟨heP,heQ⟩ := (mem_componentEdges G).mp he
          exact max_le (hlastpos _ heQ) (hlastpos _ ((componentEnds G hQ heP).mp heQ))
        let before := (univ : Finset (Fin ranks.card)).filter (fun i => pos i < high)
        have hb : before.Nonempty := ⟨i₀,mem_filter.mpr ⟨mem_univ _,hfirstpos.symm ▸ hfpos⟩⟩
        let i := before.max' hb
        have hi : pos i < high := (mem_filter.mp (before.max'_mem hb)).2
        have hin : i.val < n := by
          by_contra h
          exact not_lt_of_ge (hhigh.trans ((hpos iₙ i).mpr (le_of_not_gt h))) hi
        have hdiv : (i.val/t)*t ≤ i.val := Nat.div_mul_le_self _ _
        let j : indices := ⟨i.val/t,mem_filter.mpr ⟨mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right hin.le)),hdiv.trans_lt hin⟩⟩
        have hj₁ : (start j).val ≤ i.val := hdiv
        have hj₂ : i.val < (finish j).val := by
          change i.val < min ((i.val/t+1)*t) n
          exact lt_min ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)) hin
        have hfinish : high ≤ pos (finish j) := by
          by_contra h
          have hmem : finish j ∈ before := mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩
          exact not_le_of_gt hj₂ (before.le_max' _ hmem)
        have hed : e ∈ piece j :=
          (hpiece j e).mpr ⟨he,((hpos (start j) i).mpr hj₁).trans_lt hi,hfinish⟩
        exact mem_biUnion.mpr ⟨piece j,mem_image_of_mem _ (mem_attach _ _),hed⟩
    refine ⟨C,hpiece_cover,?_,?_,?_,?_⟩
    · intro D hD
      obtain ⟨j,_,rfl⟩ := mem_image.mp hD
      let u := vertex (start j)
      let v := vertex (finish j)
      have hlt := (hlt (start j) (finish j)).mpr (hidx j)
      have hu : o.rank u = pos (start j) := (hv _).2
      have hv' : o.rank v = pos (finish j) := (hv _).2
      have hrene : u ≠ v := fun h => (ne_of_lt hlt) (hu.symm.trans (h ▸ hv'))
      refine ⟨u,v,hrene,(hS (hv _).1).2,(hS (hv _).1).2,rfl,?_⟩
      let Z := (univ : Shore G).filter (fun w => G.terminal w ∧ G.onPath P (piece j) w)
      have hZ (w : V G) (hw : w ∈ Z) : w ∈ S ∧ pos (start j) ≤ o.rank w ∧ o.rank w ≤ pos (finish j) := by
        obtain ⟨_,hwT,hwP⟩ := mem_filter.mp hw
        have hh := ComponentOrder.onPath_rank_between G o hp.2.2.1 hQ (hleft j) (hright j) hwP
        change w ∈ Q ∧ min (o.rank u) (o.rank v) ≤ o.rank w ∧ o.rank w ≤ max (o.rank u) (o.rank v) at hh
        rw [hu,hv',min_eq_left hlt.le,max_eq_right hlt.le] at hh
        exact ⟨mem_filter.mpr ⟨hh.1,hwT⟩,hh.2⟩
      let I := (univ : Finset (Fin ranks.card)).filter (fun i => (start j).val ≤ i.val ∧ i.val ≤ (finish j).val)
      let F (w : V G) := if h : w ∈ S then index w h else i₀
      have hF : (↑Z : Set (V G)).MapsTo F (↑I : Set (Fin ranks.card)) := by
        intro w hw
        obtain ⟨hwS,hw₁,hw₂⟩ := hZ w hw
        have hi : (start j).val ≤ (index w hwS).val ∧ (index w hwS).val ≤ (finish j).val := by
          rw [← hpos,← hpos,hindex _ hwS]
          exact ⟨hw₁,hw₂⟩
        exact mem_filter.mpr ⟨mem_univ _,by simpa only [F,dite_eq_left hwS] using hi⟩
      have hInj : (↑Z : Set (V G)).InjOn F := by
        intro a ha b hb he
        have haS := (hZ a ha).1
        have hbS := (hZ b hb).1
        have h := congrArg pos he
        simp only [F,dite_eq_left haS,dite_eq_left hbS,hindex] at h
        exact o.rank_injective (hS haS).1 (hS hbS).1 h
      have hcard := (card_le_card_of_injOn F hF hInj).trans (finite_index_interval_card _ _ _)
      change Z.card ≤ t+1
      have hlen : (finish j).val ≤ (start j).val + t := by
        change min ((j.val+1)*t) n ≤ j.val*t+t
        simpa only [Nat.add_mul,one_mul] using min_le_left ((j.val+1)*t) n
      omega
    · have hsep (i j : indices) (hij : i.val < j.val) : Disjoint (piece i) (piece j) := by
        have hle : (finish i).val ≤ (start j).val :=
          (min_le_left _ _).trans (Nat.mul_le_mul_right t hij)
        exact disjoint_left.mpr fun e hei hej =>
          (not_lt_of_ge (((hpiece i e).mp hei).2.2.trans ((hpos (finish i) (start j)).mpr hle)))
            ((hpiece j e).mp hej).2.1
      intro D hD E hE hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hD
      obtain ⟨j,_,rfl⟩ := mem_image.mp hE
      have hij : i.val ≠ j.val := fun h => hne (congrArg piece (Subtype.ext h))
      rcases (ne_iff_lt_or_gt.mp hij) with h | h
      · exact hsep i j h
      · exact (hsep j i h).symm
    · have h₁ : C.card ≤ n/t+1 := (card_image_le.trans (by rw [card_attach])).trans
        ((card_le_card (filter_subset _ _)).trans_eq (card_range _))
      have h₂ : n ≤ S.card := by dsimp [n]; omega
      have h := Nat.div_le_div_right (c := t) h₂
      change C.card ≤ 1 + S.card/t
      omega
    · rw [dite_eq_left hQn]
      change C = componentPieces G P Q o.rank t
      ext D
      constructor
      · intro hD
        obtain ⟨j,_,rfl⟩ := mem_image.mp hD
        apply mem_image.mpr
        refine ⟨(vertex (start j),vertex (finish j)),mem_filter.mpr ⟨mem_product.mpr ⟨(hv _).1,(hv _).1⟩,?_⟩,rfl⟩
        dsimp only
        rw [hRank _ (hv _).1,hRank _ (hv _).1,hIndexVertex,hIndexVertex,← hcard]
        exact ⟨hidx j,by simp [start],by
          change min ((j.val+1)*t) n = min (j.val*t+t) n
          rw [Nat.add_mul,one_mul]⟩
      · intro hD
        obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hD
        obtain ⟨huv,h⟩ := mem_filter.mp huv
        obtain ⟨hu,hvS⟩ := mem_product.mp huv
        change u ∈ S at hu
        change v ∈ S at hvS
        dsimp only at h
        rw [hRank u hu,hRank v hvS,← hcard] at h
        let i := index u hu
        let k := index v hvS
        have hi : i.val < n := by have := h.1; have := k.isLt; dsimp only [n] at *; omega
        have hProd : (i.val/t)*t = i.val := by
          have hSum := Nat.mod_add_div i.val t
          rw [h.2.1,zero_add,Nat.mul_comm] at hSum
          exact hSum
        let j : indices := ⟨i.val/t,mem_filter.mpr ⟨mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)),by rw [hProd]; exact hi⟩⟩
        have hStart : start j = i := Fin.ext hProd
        have hFinish : finish j = k := by
          apply Fin.ext
          change min ((i.val/t+1)*t) n = k.val
          rw [Nat.add_mul,one_mul,hProd]
          exact h.2.2.symm
        exact mem_image.mpr ⟨j,mem_attach _ _,by
          change G.path P (vertex (start j)) (vertex (finish j)) = G.path P u v
          rw [hStart,hFinish,hVertexIndex u hu,hVertexIndex v hvS]⟩
  · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp hQn],by simp,by simp,by simp,by simp [hQn]⟩

lemma chain_cover_from_components (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    {P : Edges G} {t : ℕ} (ht : 0 < t) (F : Shore G → Finset (Edges G))
    (hF : ∀ Q ∈ G.components P,
      (F Q).biUnion id = G.componentEdges P Q ∧
      (∀ D ∈ F Q, ∃ u v, u ≠ v ∧ G.terminal u ∧ G.terminal v ∧ D = G.path P u v ∧
        ((univ : Shore G).filter (fun w => G.terminal w ∧ G.onPath P D w)).card ≤ t+1) ∧
      (∀ D ∈ F Q, ∀ E ∈ F Q, D ≠ E → Disjoint D E) ∧ (F Q).card ≤ 1 + (G.terminals Q).card/t) :
    G.chainCover P ((G.components P).biUnion F) t := by
  classical
  have hloop := hx.1.2.2.1.2.1
  let comp := G.components P
  let C := comp.biUnion F
  refine ⟨?_,?_,?_,?_⟩
  · ext e
    constructor
    · intro he
      obtain ⟨D,hD,heD⟩ := mem_biUnion.mp he
      obtain ⟨Q,hQ,hDQ⟩ := mem_biUnion.mp hD
      have heQ : e ∈ G.componentEdges P Q :=
        (hF Q hQ).1 ▸ mem_biUnion.mpr ⟨D,hDQ,heD⟩
      exact ((mem_componentEdges G).mp heQ).1
    · intro he
      let Q := G.component P (G.ends e).1
      have hQ : Q ∈ comp := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
      have heQ : e ∈ G.componentEdges P Q := (mem_componentEdges G).mpr
        ⟨he,(mem_component_iff G _ _ _).mpr (joined_refl G _ _)⟩
      obtain ⟨D,hDQ,heD⟩ := mem_biUnion.mp ((hF Q hQ).1.symm ▸ heQ)
      exact mem_biUnion.mpr ⟨D,mem_biUnion.mpr ⟨Q,hQ,hDQ⟩,heD⟩
  · intro D hD
    obtain ⟨Q,hQ,hDQ⟩ := mem_biUnion.mp hD
    exact (hF Q hQ).2.1 D hDQ
  · intro D hD E hE hn
    obtain ⟨Q,hQ,hDQ⟩ := mem_biUnion.mp hD
    obtain ⟨R,hR,hER⟩ := mem_biUnion.mp hE
    by_cases heq : Q = R
    · subst R
      exact (hF Q hQ).2.2.1 D hDQ E hER hn
    refine disjoint_left.mpr fun e heD heE => heq ?_
    have h₁ : e ∈ G.componentEdges P Q := (hF Q hQ).1 ▸ mem_biUnion.mpr ⟨D,hDQ,heD⟩
    have h₂ : e ∈ G.componentEdges P R := (hF R hR).1 ▸ mem_biUnion.mpr ⟨E,hER,heE⟩
    exact (component_eq_of_mem G hQ ((mem_componentEdges G).mp h₁).2).symm.trans
      (component_eq_of_mem G hR ((mem_componentEdges G).mp h₂).2)
  · have hC : C.card ≤ ∑ Q ∈ comp, (1+(G.terminals Q).card/t) :=
      card_biUnion_le.trans (sum_le_sum fun Q hQ => (hF Q hQ).2.2.2)
    have hT : (∑ Q ∈ comp, (G.terminals Q).card) ≤ 2*G.k :=
      (sum_component_terminal_cards G P).le.trans (card_all_terminals G hx.2.1 hloop)
    have hdiv : (∑ Q ∈ comp, (G.terminals Q).card/t) ≤ 2*G.k/t := by
      apply (Nat.le_div_iff_mul_le ht).mpr
      rw [sum_mul]
      exact (sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans hT
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hC
    exact hC.trans (add_le_add_right hdiv comp.card)

/-- The total number of chains is bounded by the number of paths and the terminal budget. -/
theorem exists_chain_cover (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    {P : Edges G} (hp : G.pathOutcome P) {t : ℕ} (ht : 0 < t) :
    ∃ C, G.chainCover P C t := by
  let order (Q : Shore G) (hQ : Q ∈ G.components P) (hne : (G.componentEdges P Q).Nonempty) :=
    Classical.choice (exists_component_order G hp.2.2 hQ hne)
  let build (Q : Shore G) (hQ : Q ∈ G.components P) := component_chains G hp hQ ht (order Q hQ)
  let F (Q : Shore G) := if hQ : Q ∈ G.components P then (build Q hQ).choose else ∅
  refine ⟨_,chain_cover_from_components G K x hx ht F ?_⟩
  intro Q hQ
  have h := (build Q hQ).choose_spec
  simpa only [F,dite_eq_left hQ] using (show _ ∧ _ ∧ _ ∧ _ from ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)

end BoundedWeights
