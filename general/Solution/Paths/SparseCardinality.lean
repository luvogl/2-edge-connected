module

public import Solution.Paths.PathCutWitnesses
public import Solution.Paths.TerminalParity
import Mathlib.Tactic

/-! Two retained links cannot share a witness path. Otherwise the parity
of their witness cuts gives a quotient cut with just those two links. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

private theorem cut_pair_of_shared_witness {P Y : Edges G} (hp : G.paths P)
    {S : Finset (Shore G)} (hS : S ⊆ G.components P)
    (hreg : ∀ a ∈ G.internal Y (S.biUnion id), G.localTerminals P a)
    {e g : E G} (he : e ∈ G.internal Y (S.biUnion id)) (hg : g ∈ G.internal Y (S.biUnion id))
    (hne : e ≠ g) {C T U : Shore G} (hC : C ∈ S) {f k : E G}
    (hf : f ∈ G.componentEdges P C) (hk : k ∈ G.componentEdges P C)
    (hPT : G.cut P T = {f}) (hPU : G.cut P U = {k}) (hYT : G.cut Y T = {e}) (hYU : G.cut Y U = {g}) :
    ∃ B ⊆ S, B.Nonempty ∧ B ≠ S ∧
      G.cut (G.internal Y (S.biUnion id)) (B.biUnion id) = {e,g} := by
  let E := G.internal Y (S.biUnion id)
  let parity (u : V G) : Prop := ¬ (u ∈ T ↔ u ∈ U)
  let B := S.filter fun D => ∃ u ∈ D, G.degree P u ≤ 1 ∧ parity u
  let W := B.biUnion id
  have hpar (D : Shore G) (hD : D ∈ S) {u v : V G} (hu : u ∈ D) (hv : v ∈ D)
      (hu₁ : G.degree P u ≤ 1) (hv₁ : G.degree P v ≤ 1) : parity u ↔ parity v := by
    by_cases h : D = C
    · subst D
      exact G.terminal_cut_parity hp (hS hD) hf hk hPT hPU hu hv hu₁ hv₁
    · have h₁ := G.component_flat_away_from_cut (hS hC) (hS hD) h hf hPT hu hv
      have h₂ := G.component_flat_away_from_cut (hS hC) (hS hD) h hk hPU hu hv
      unfold parity
      tauto
  have hw (u : V G) (hu : u ∈ S.biUnion id) (hdeg : G.degree P u ≤ 1) : u ∈ W ↔ parity u := by
    constructor
    · intro hw
      obtain ⟨D,hD,hu⟩ := mem_biUnion.mp hw
      obtain ⟨hDS,v,hv,hvdeg,hparity⟩ := mem_filter.mp hD
      exact (hpar D hDS hu hv hdeg hvdeg).mpr hparity
    · intro h
      obtain ⟨D,hD,hu⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,u,hu,hdeg,h⟩,hu⟩
  have heq : G.cut E W = {e,g} := by
    ext x
    simp only [G.mem_cut_iff,mem_insert,mem_singleton]
    by_cases hx : x ∈ E
    · obtain ⟨hxY,hxL,hxR⟩ := mem_filter.mp hx
      obtain ⟨hld,hrd⟩ := hreg x hx
      have hxT : ¬ ((G.ends x).1 ∈ T ↔ (G.ends x).2 ∈ T) ↔ x = e := by
        rw [← mem_singleton,← hYT,G.mem_cut_iff]
        exact ⟨fun h => ⟨hxY,h⟩,And.right⟩
      have hxU : ¬ ((G.ends x).1 ∈ U ↔ (G.ends x).2 ∈ U) ↔ x = g := by
        rw [← mem_singleton,← hYU,G.mem_cut_iff]
        exact ⟨fun h => ⟨hxY,h⟩,And.right⟩
      rw [hw _ hxL hld,hw _ hxR hrd]
      have hnot : ¬ (x = e ∧ x = g) := fun h => hne (h.1.symm.trans h.2)
      unfold parity
      tauto
    · have hne₁ : x ≠ e := fun h => hx (h.symm ▸ he)
      have hne₂ : x ≠ g := fun h => hx (h.symm ▸ hg)
      simp only [hx,false_and,hne₁,hne₂,or_false]
  have hn : (G.cut E W).Nonempty := heq.symm ▸ insert_nonempty _ _
  refine ⟨B,filter_subset _ _,?_,?_,heq⟩
  · by_contra! h
    rw [show W = ∅ by simp [W,h]] at hn
    simp [cut] at hn
  · intro h
    rw [show W = S.biUnion id by simp only [W,h]] at hn
    obtain ⟨a,ha⟩ := hn
    obtain ⟨ha,hsep⟩ := (G.mem_cut_iff _ _ _).mp ha
    exact hsep (iff_of_true (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2)

theorem retainedPathLinks_card (P X : Edges G) (hp : G.paths P) (hx : G.betweenChildren P X) :
    (G.retainedPathLinks P X).card ≤ 2*((G.components P).card-1) := by
  let Y := G.retainedPathLinks P X
  by_contra! hlarge
  have hsub := (G.retainedPathLinks_spec P X hx).1
  have hY : G.betweenChildren P Y := fun e he => hx e (hsub he)
  obtain ⟨S,hS,hn,hcount,hthree⟩ := G.exists_min_overfull hY hlarge
  let E := G.internal Y (S.biUnion id)
  have hw := G.retained_overfull_witnesses hx hS hthree
  have hex (e : E) : ∃ C ∈ S, ∃ f ∈ G.componentEdges P C, ∃ T : Shore G, G.cut P T = {f} ∧ G.cut Y T = {e.val} :=
    (hw e.val e.property).2
  choose C hC f hf T hPT hYT using hex
  let map (e : E) : S := ⟨C e,hC e⟩
  have hinj : Function.Injective map := by
    intro e g h
    apply Subtype.ext
    by_contra heq
    have hCeq : C e = C g := congrArg Subtype.val h
    have hg : f g ∈ G.componentEdges P (C e) := hCeq.symm ▸ hf g
    obtain ⟨B,hB,hBn,hne,hcut⟩ := G.cut_pair_of_shared_witness hp hS
      (fun a ha => (hw a ha).1) e.property g.property heq (hC e) (hf e) hg
      (hPT e) (hPT g) (hYT e) (hYT g)
    have hb := hthree B hB hBn hne
    rw [hcut,card_pair heq] at hb
    omega
  have hl := Fintype.card_le_of_injective map hinj
  simp only [Fintype.card_coe] at hl
  change 2*(S.card-1) < E.card at hcount
  omega

end WeightedECSS.Graph
