module

public import Solution.Normalization.CanonicalReduction
import Mathlib.Tactic

/-! Valid reductions use the same numbering of free blocks and labels. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph.Reduction

variable {G N P : Graph} {R : Reduction G N} {S : Reduction G P}

theorem vertex_same_class (hr : R.valid G) (hs : S.valid G) (u v : V G) :
    R.vertex u = R.vertex v ↔ S.vertex u = S.vertex v :=
  (hr.2.2.1 u v).trans (hs.2.2.1 u v).symm

theorem vertex_rep (hr : R.valid G) (u : V G) : R.vertex (G.representative u) = R.vertex u :=
  (hr.2.2.1 _ _).mpr (G.robust_symm (G.robust_representative u))

theorem vertex_lt_rep_lt (hr : R.valid G) {u v : V G} (h : R.vertex u < R.vertex v) :
    G.representative u < G.representative v := by
  have h' : R.vertex u < R.vertex (G.representative v) := by rwa [vertex_rep hr]
  obtain ⟨w,hw,heq⟩ := hr.2.2.2.1 _ _ h'
  have he : G.representative w = G.representative u :=
    (G.representative_eq_iff _ _).mpr ((hr.2.2.1 _ _).mp heq)
  simpa only [he] using lt_of_le_of_lt (G.representative_le w) hw

theorem vertex_lt_iff (hr : R.valid G) (hs : S.valid G) (u v : V G) :
    R.vertex u < R.vertex v ↔ S.vertex u < S.vertex v := by
  have forward {A B : Graph} {T : Reduction G A} {U : Reduction G B}
      (ht : T.valid G) (hu : U.valid G) (h : T.vertex u < T.vertex v) : U.vertex u < U.vertex v := by
    rcases lt_trichotomy (U.vertex u) (U.vertex v) with hlt | heq | hgt
    · exact hlt
    · exact False.elim (h.ne ((vertex_same_class ht hu _ _).mpr heq))
    · exact False.elim ((vertex_lt_rep_lt ht h).asymm (vertex_lt_rep_lt hu hgt))
  exact ⟨forward hr hs,forward hs hr⟩

private def vertexOrderIso (hr : R.valid G) (hs : S.valid G) : V N ≃o V P where
  toFun i := S.vertex (Classical.choose (hr.1 i))
  invFun j := R.vertex (Classical.choose (hs.1 j))
  left_inv i := by
    refine ((vertex_same_class hr hs _ _).mpr (Classical.choose_spec (hs.1 _))).trans ?_
    exact Classical.choose_spec (hr.1 _)
  right_inv j := by
    refine ((vertex_same_class hr hs _ _).mp (Classical.choose_spec (hr.1 _))).trans ?_
    exact Classical.choose_spec (hs.1 _)
  map_rel_iff' {i j} := by
    change S.vertex (Classical.choose (hr.1 i)) ≤ S.vertex (Classical.choose (hr.1 j)) ↔ i ≤ j
    rw [← not_lt,← not_lt,← vertex_lt_iff hr hs]
    rw [Classical.choose_spec (hr.1 i),Classical.choose_spec (hr.1 j)]

private theorem vertexOrderIso_apply (hr : R.valid G) (hs : S.valid G) (u : V G) :
    vertexOrderIso hr hs (R.vertex u) = S.vertex u :=
  (vertex_same_class hr hs _ _).mp (Classical.choose_spec (hr.1 _))

theorem image_eq_kept (hr : R.valid G) : (univ : Edges N).image R.edge = G.keptLabels := by
  ext e
  rw [G.keptLabels_iff]
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have hi := hr.2.2.2.2.1 i
    rw [hi.1] at hi
    intro hq
    apply hi.2.1
    exact (hr.2.2.1 _ _).mpr ((G.quotientVertex_eq_iff _ _).mp hq)
  · intro h
    apply hr.2.2.2.2.2
    intro he
    exact h ((G.quotientVertex_eq_iff _ _).mpr ((hr.2.2.1 _ _).mp he))

private def retainedOrderIso (hr : R.valid G) : E N ≃o {e : E G // e ∈ G.keptLabels} :=
  StrictMono.orderIsoOfSurjective
    (fun i => ⟨R.edge i, image_eq_kept hr ▸ mem_image_of_mem R.edge (mem_univ i)⟩)
    (fun _ _ h => hr.2.1 h)
    (fun e => by
      have he : e.val ∈ (univ : Edges N).image R.edge :=
        (image_eq_kept hr).symm ▸ e.property
      obtain ⟨i,_,hi⟩ := mem_image.mp he
      exact ⟨i,Subtype.ext hi⟩)

private def edgeOrderIso (hr : R.valid G) (hs : S.valid G) : E N ≃o E P :=
  (retainedOrderIso hr).trans (retainedOrderIso hs).symm

private theorem edgeOrderIso_apply (hr : R.valid G) (hs : S.valid G) (e : E N) :
    S.edge (edgeOrderIso hr hs e) = R.edge e := by
  have h := (retainedOrderIso hs).apply_symm_apply ((retainedOrderIso hr) e)
  exact congrArg Subtype.val h

private lemma fin_orderIso_card {n m : ℕ} (a : Fin n ≃o Fin m) : n = m := by
  simpa only [Fintype.card_fin] using Fintype.card_congr a.toEquiv

private lemma fin_orderIso_val {n m : ℕ} (a : Fin n ≃o Fin m) (i : Fin n) :
    (a i).val = i.val := by
  have h := fin_orderIso_card a
  have he : a = Fin.castOrderIso h := Subsingleton.elim _ _
  rw [he]
  rfl

theorem valid_graph_eq (hr : R.valid G) (hs : S.valid G) : N = P := by
  let a := vertexOrderIso hr hs
  let b := edgeOrderIso hr hs
  have hn := fin_orderIso_card a
  have hm := fin_orderIso_card b
  have hv (u : V G) : (S.vertex u).val = (R.vertex u).val := by
    rw [← vertexOrderIso_apply hr hs u]
    exact fin_orderIso_val a (R.vertex u)
  have hc (i : E N) : P.c (b i) = N.c i := by
    rw [(hs.2.2.2.2.1 (b i)).2.2,edgeOrderIso_apply hr hs i,(hr.2.2.2.2.1 i).2.2]
  have hEnds (i : E N) : ((P.ends (b i)).1.val,(P.ends (b i)).2.val) =
      ((N.ends i).1.val,(N.ends i).2.val) := by
    rw [(hs.2.2.2.2.1 (b i)).1,edgeOrderIso_apply hr hs i,(hr.2.2.2.2.1 i).1]
    exact Prod.ext (hv _) (hv _)
  have hb (i : E N) : (b i).val = i.val := fin_orderIso_val b i
  cases N with
  | mk n m ends c nonneg =>
    cases P with
    | mk n' m' ends' c' nonneg' =>
      dsimp only [V,E] at hn hm
      change n = n' at hn
      change m = m' at hm
      subst n'
      subst m'
      have hh (i : Fin m) : b i = i := Fin.ext (hb i)
      have hce : c' = c := funext fun i => by simpa only [hh i] using hc i
      have he : ends' = ends := funext fun i =>
        Prod.ext (Fin.ext (congrArg Prod.fst (by simpa only [hh i] using hEnds i)))
          (Fin.ext (congrArg Prod.snd (by simpa only [hh i] using hEnds i)))
      subst c'
      subst ends'
      rfl

theorem valid_graph_canonical (hr : R.valid G) : N = G.canonicalGraph :=
  valid_graph_eq hr G.canonicalReduction_valid

end WeightedECSS.Graph.Reduction
