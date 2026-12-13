module

public import Solution.Frontier.StateAssembly
import Mathlib.Tactic

/-! Choose the first cheapest compatible stored state at each physical
stop and account for its purchase and witnessing exits. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure StopData where
  G : Graph
  d : Guide G
  C : Shore G
  X : Edges G
  table : List (State G)

namespace StopData

variable (a : StopData)

@[expose] def score (i : Fin a.table.length) : ℚ :=
  a.G.cost a.d (a.table.get i).bought + a.G.cost a.d (a.G.internal (a.table.get i).exits a.C)

@[expose] def valid (F : Shore a.G) (i : Fin a.table.length) : Prop :=
  a.G.canStop a.C a.X F (a.table.get i)

@[expose] def rivals (F : Shore a.G) : Finset (Fin a.table.length) := univ.filter (a.valid F)

@[expose] def best (F : Shore a.G) : Option (Fin a.table.length) :=
  (List.finRange a.table.length).find? fun i => decide (a.valid F i ∧ ∀ j, a.valid F j → a.score i ≤ a.score j)

lemma best_spec {F : Shore a.G} {i : Fin a.table.length} (h : a.best F = some i) :
    a.valid F i ∧ ∀ j, a.valid F j → a.score i ≤ a.score j := by
  unfold best at h
  have he := List.find?_some h
  exact of_decide_eq_true he

lemma best_of_available {F : Shore a.G} (h : ∃ t ∈ a.table, a.G.canStop a.C a.X F t) :
    ∃ i, a.best F = some i := by
  have hn : (a.rivals F).Nonempty := by
    obtain ⟨t,ht,ht'⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,ht'⟩⟩
  obtain ⟨i,hi,hi'⟩ := (a.rivals F).exists_min_image a.score hn
  cases hBest : a.best F with
  | none =>
    have hNone := List.find?_eq_none.mp hBest i (List.mem_finRange i)
    exact (hNone (decide_eq_true ⟨(mem_filter.mp hi).2,fun j hj => hi' j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩)).elim
  | some i => exact ⟨i,rfl⟩

lemma stopPrice_eq {F : Shore a.G} (hF : F.card ≠ 1) {i : Fin a.table.length} (h : a.best F = some i) :
    a.G.stopPrice a.d a.C a.X a.table F = (a.score i : ℝ) := by
  unfold stopPrice
  rw [ite_eq_right hF]
  have hBest := a.best_spec h
  apply IsLeast.csInf_eq
  refine ⟨⟨a.table.get i,List.get_mem _ _,hBest.1,rfl⟩,?_⟩
  rintro _ ⟨t,ht,hT,rfl⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
  exact_mod_cast hBest.2 j hT

@[expose] def state (F : Shore a.G) : Option (State a.G) :=
  if F.card = 1 then none else (a.best F).map a.table.get

@[expose] def bought (F : Shore a.G) : Edges a.G := (a.state F).elim ∅ State.bought
@[expose] def exits (F : Shore a.G) : Edges a.G := (a.state F).elim ∅ State.exits

lemma best_state_props {u : Point a.G} (hTab : a.G.stateTable a.d u a.C a.table)
    {F : Shore a.G} (hF : F ⊂ a.C) {i : Fin a.table.length} (hi : a.best F = some i) :
    a.G.statePurchase F (a.table.get i).exits (a.table.get i).bought ∧
    ((a.table.get i).exits ⊆ a.G.cut univ F ∧ (a.table.get i).exits.card = 2) ∧
    ((a.table.get i).exits ⊆ a.G.internal univ a.C ∪ a.X ∧ (a.G.cut a.X F).card ≤ 1) := by
  have h := a.best_spec hi |>.1
  change (a.table.get i).cluster = F ∧ _ at h
  have hStored := hTab _ (List.get_mem _ i)
  rw [h.1] at hStored
  obtain ⟨_,hIX,hPurchase⟩ := hStored
  have hN : F ≠ univ := fun hEq => (hEq ▸ hF).not_ge (subset_univ _)
  have hExits := hIX.2.2
  rw [ite_eq_right hN] at hExits
  exact ⟨hPurchase,hExits.2,h.2⟩

def stored {u : Point a.G} {members : Finset (Shore a.G)} (hTab : a.G.stateTable a.d u a.C a.table)
    (hFront : a.G.frontier a.d a.C a.X a.table members) : StoredPurchases a.G a.C a.X members := by
  have hAvail {F : Shore a.G} (hF : F ∈ members) (hOne : F.card ≠ 1) :
      ∃ i, a.best F = some i := a.best_of_available ((hFront.2.2 F hF).2.2.resolve_left hOne)
  have hState {F : Shore a.G} (hOne : F.card ≠ 1) {i : Fin a.table.length} (hi : a.best F = some i) :
      a.state F = some (a.table.get i) := by simp [state,hOne,hi]
  refine ⟨a.bought,a.exits,?_,?_,?_,?_⟩
  · intro F hF
    by_cases hOne : F.card = 1
    · simp [bought,state,hOne]
    · obtain ⟨i,hi⟩ := hAvail hF hOne
      simpa only [bought,hState hOne hi,Option.elim_some] using
        (a.best_state_props hTab (hFront.2.2 F hF).1 hi).1.1
  all_goals
    intro F hF hBig
    have hOne := ne_of_gt hBig
    obtain ⟨i,hi⟩ := hAvail hF hOne
    have hp := a.best_state_props hTab (hFront.2.2 F hF).1 hi
    first
    | simpa only [bought,exits,hState hOne hi,Option.elim_some] using hp.1
    | simpa only [exits,hState hOne hi,Option.elim_some] using hp.2.1
    | simpa only [exits,hState hOne hi,Option.elim_some] using hp.2.2

lemma stored_price_eq {u : Point a.G} {members : Finset (Shore a.G)} (hTab : a.G.stateTable a.d u a.C a.table)
    (hFront : a.G.frontier a.d a.C a.X a.table members) {F : Shore a.G} (hF : F ∈ members) :
    let p := a.stored hTab hFront
    ((a.G.cost a.d (p.bought F) + a.G.cost a.d (a.G.internal (p.exits F) a.C) : ℚ) : ℝ) =
      a.G.stopPrice a.d a.C a.X a.table F := by
  change _ = _
  by_cases hOne : F.card = 1
  · simp [stored,bought,exits,state,hOne,stopPrice,internal,cost]
  · obtain ⟨i,hi⟩ := a.best_of_available ((hFront.2.2 F hF).2.2.resolve_left hOne)
    rw [a.stopPrice_eq hOne hi]
    simp only [stored,bought,exits,state,ite_eq_right hOne,hi,Option.map_some,Option.elim_some,score]

end StopData

theorem cost_union_le (G : Graph) (d : Guide G) (hd : ∀ e, 0 ≤ d e) (A B : Edges G) :
    G.cost d (A ∪ B) ≤ G.cost d A + G.cost d B := by
  unfold cost
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun e _ => hd e)

lemma cost_biUnion_le {ι : Type} (G : Graph) (d : Guide G) (hd : ∀ e, 0 ≤ d e) (I : Finset ι) (f : ι → Edges G) :
    G.cost d (I.biUnion f) ≤ ∑ i ∈ I, G.cost d (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [cost]
  | insert j J hj ih =>
    rw [biUnion_insert,sum_insert hj]
    exact (cost_union_le G d hd _ _).trans (add_le_add (le_refl _) ih)

theorem StopData.combined_cost (a : StopData) {u : Point a.G} {members : Finset (Shore a.G)}
    (hTab : a.G.stateTable a.d u a.C a.table) (hFront : a.G.frontier a.d a.C a.X a.table members)
    (hd : ∀ e, 0 ≤ a.d e) (B : Edges a.G) :
    (a.G.cost a.d ((a.stored hTab hFront).combine B) : ℝ) ≤
      (a.G.cost a.d B : ℝ) + ∑ F ∈ members, a.G.stopPrice a.d a.C a.X a.table F := by
  let p := a.stored hTab hFront
  let addStop := fun F => p.bought F ∪ a.G.internal (p.exits F) a.C
  have he : a.G.cost a.d (p.combine B) ≤ a.G.cost a.d B +
      ∑ F ∈ members, (a.G.cost a.d (p.bought F) + a.G.cost a.d (a.G.internal (p.exits F) a.C)) := calc
    _ ≤ a.G.cost a.d B + a.G.cost a.d (members.biUnion addStop) := cost_union_le _ _ hd _ _
    _ ≤ a.G.cost a.d B + ∑ F ∈ members, a.G.cost a.d (addStop F) :=
      add_le_add (le_refl _) (cost_biUnion_le _ _ hd _ _)
    _ ≤ _ := add_le_add (le_refl _) (sum_le_sum fun F _ => cost_union_le _ _ hd _ _)
  have he' := (Rat.cast_le (K := ℝ)).mpr he
  push_cast at he'
  apply he'.trans
  apply add_le_add (le_refl _)
  apply sum_le_sum
  intro F hF
  have hEq := a.stored_price_eq hTab hFront hF
  push_cast at hEq
  exact hEq.le

end WeightedECSS.Frontier
