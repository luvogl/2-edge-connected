module

public import Solution.Paths.BlockShore
import Solution.Graph.Connectivity
import Solution.Graph.ComponentEdges

/-! Reduce the retention conditions to tests on the physical masks of seeded blocks. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private lemma component_nonempty {P : Edges G} {C : Shore G} (hC : C ∈ G.components P) : C.Nonempty := by
  obtain ⟨v,rfl⟩ := (mem_components_iff G P C).mp hC
  exact ⟨v,(mem_component_iff G P v v).mpr (joined_refl G P v)⟩

@[expose] def shoreConnected (A : Edges G) (S : Shore G) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.shoreJoined A S u v

lemma shoreConnected_iff {P X : Edges G} {B : Groups G} (hB : B ⊆ G.components P) :
    G.shoreConnected (P ∪ X) (B.biUnion id) ↔ G.qConnected X B := by
  rw [qConnected_iff_quotientReach]
  constructor
  · intro h C hC D hD
    obtain ⟨u,hu⟩ := component_nonempty G (hB hC)
    obtain ⟨v,hv⟩ := component_nonempty G (hB hD)
    have hJ := (quotientReach_iff_joined G hB u v).mpr (h u (mem_biUnion.mpr ⟨C,hC,hu⟩) v
      (mem_biUnion.mpr ⟨D,hD,hv⟩))
    rwa [component_eq_of_mem G (hB hC) hu,component_eq_of_mem G (hB hD) hv] at hJ
  · intro h u hu v hv
    exact (quotientReach_iff_joined G hB u v).mp
      (h _ ((mem_biUnion_components_iff G hB u).mp hu) _ ((mem_biUnion_components_iff G hB v).mp hv))

@[expose] def attachmentMask (X : Edges G) (C S : Shore G) : Shore G :=
  univ.filter fun u => u ∈ C ∧ ∃ e ∈ X, ∃ b : Bool,
    (G.arcEnds (e,b)).1 = u ∧ (G.arcEnds (e,b)).2 ∈ S

@[expose] def spansPositions (P : Edges G) (A B : Shore G) : Prop :=
  ∃ u ∈ B, ∃ w ∈ B, ∀ a ∈ A, a = u ∨ a = w ∨ G.onPath P (G.path P u w) a

lemma positions_eq_mask (X : Edges G) (C : Shore G) (B : Groups G) :
    G.positions X C B = G.attachmentMask X C (B.biUnion id) := rfl

@[expose] def twoComponentShore (P : Edges G) (e : E G) (S : Shore G) : Prop :=
  ∀ v ∈ S, v ∈ G.component P (G.ends e).1 ∨ v ∈ G.component P (G.ends e).2

lemma twoComponentShore_iff {P : Edges G} {e : E G} {B : Groups G}
    (hBP : B ⊆ G.components P) (he : e ∈ G.exterior P)
    (hL : G.component P (G.ends e).1 ∈ B) (hR : G.component P (G.ends e).2 ∈ B) :
    G.twoComponentShore P e (B.biUnion id) ↔ B.card = 2 := by
  let u := (G.ends e).1
  let v := (G.ends e).2
  let C := G.component P u
  let D := G.component P v
  let pair : Groups G := {C,D}
  have hn : C ≠ D := fun h => (mem_filter.mp he).2 ((component_eq_iff G P u v).mp h)
  have hCard : pair.card = 2 := card_pair hn
  have hSub : pair ⊆ B := insert_subset hL (singleton_subset_iff.mpr hR)
  constructor
  · intro h
    have hRev : B ⊆ pair := by
      intro E hE
      obtain ⟨w,hw⟩ := component_nonempty G (hBP hE)
      have hCases := h w (mem_biUnion.mpr ⟨E,hE,hw⟩)
      have heq : G.component P w = E := component_eq_of_mem G (hBP hE) hw
      rcases hCases with h | h
      · have h' : G.component P w = C := component_eq_of_mem G (hBP hL) h
        exact (heq.symm.trans h') ▸ mem_insert_self _ _
      · have h' : G.component P w = D := component_eq_of_mem G (hBP hR) h
        exact (heq.symm.trans h') ▸ mem_insert_of_mem (mem_singleton_self _)
    exact congrArg card (Subset.antisymm hRev hSub) |>.trans hCard
  · intro h v hv
    have heq : pair = B := eq_of_subset_of_card_le hSub (hCard.symm ▸ h ▸ le_rfl)
    obtain ⟨A,hA,hAv⟩ := mem_biUnion.mp hv
    have hm : A ∈ pair := heq.symm ▸ hA
    rcases mem_insert.mp hm with heq' | heq'
    · have hvC : v ∈ C := heq' ▸ hAv
      exact Or.inl hvC
    · have hvD : v ∈ D := mem_singleton.mp heq' ▸ hAv
      exact Or.inr hvD

@[expose] def retainedShore (P X Y : Edges G) (e : E G) : Prop :=
  let S := G.blockShore P X e
  G.shoreConnected (P ∪ Y) S ∧
    (∀ d : V G, let C := G.component P d
      let T := S \ C
      G.shoreConnected (P ∪ Y) T ∧
        (d ∈ S → G.spansPositions P (G.attachmentMask X C T) (G.attachmentMask Y C T))) ∧
    (G.twoComponentShore P e S → 2 ≤ (G.induceEdges X S).card → 2 ≤ (G.induceEdges Y S).card)

private lemma retainedShore_iff_block {P X Y : Edges G} {B : Groups G} (hB : G.block P X B)
    {e : E G} (he : e ∈ G.exterior P) (hu : G.component P (G.ends e).1 ∈ B)
    (hv : G.component P (G.ends e).2 ∈ B) :
    G.retainedShore P X Y e ↔ G.qBlockCore Y B ∧
      (∀ C ∈ B, G.extremes P X Y C (B.erase C)) ∧
      (B.card = 2 → 2 ≤ (G.induceEdges X (B.biUnion id)).card → 2 ≤ (G.induceEdges Y (B.biUnion id)).card) := by
  let S := B.biUnion id
  rw [retainedShore,blockShore_eq G hB he hu hv]
  have hTwo := twoComponentShore_iff G hB.1 he hu hv
  rw [hTwo,shoreConnected_iff G hB.1]
  have hConn (d : V G) : G.shoreConnected (P ∪ Y) (S \ G.component P d) ↔
      G.qConnected Y (B.erase (G.component P d)) := by
    rw [← union_erase_component G hB.1]
    exact shoreConnected_iff G ((erase_subset _ _).trans hB.1)
  have hSpan (d : V G) :
      G.spansPositions P (G.attachmentMask X (G.component P d) (S \ G.component P d))
        (G.attachmentMask Y (G.component P d) (S \ G.component P d)) ↔
      G.extremes P X Y (G.component P d) (B.erase (G.component P d)) := by
    rw [← union_erase_component G hB.1,← positions_eq_mask,← positions_eq_mask]
    rfl
  constructor
  · rintro ⟨hBase,hChecks,hCard⟩
    refine ⟨⟨hB.2.1.1,hBase,?_⟩,?_,hCard⟩
    · intro C hC
      obtain ⟨d,hd⟩ := component_nonempty G (hB.1 hC)
      have hc := (hConn d).mp (hChecks d).1
      rwa [component_eq_of_mem G (hB.1 hC) hd] at hc
    · intro C hC
      obtain ⟨d,hd⟩ := component_nonempty G (hB.1 hC)
      have h := (hSpan d).mp ((hChecks d).2 (mem_biUnion.mpr ⟨C,hC,hd⟩))
      rwa [component_eq_of_mem G (hB.1 hC) hd] at h
  · rintro ⟨hBase,hExt,hCard⟩
    refine ⟨hBase.2.1,fun d => ⟨(hConn d).mpr (qBlockCore_erase G hBase _),?_⟩,hCard⟩
    intro hd
    exact (hSpan d).mpr (hExt _ ((mem_biUnion_components_iff G hB.1 d).mp hd))

theorem retained_iff_seed_checks {P X Y : Edges G} (hx : X ⊆ G.exterior P) (hy : Y ⊆ X) :
    G.retained P X Y ↔ ∀ e ∈ X, G.retainedShore P X Y e := by
  constructor
  · intro h e he
    obtain ⟨B,hB,hu,hv⟩ := exists_seed_block G he hx
    exact (retainedShore_iff_block G hB (hx he) hu hv).mpr (h.2 B hB)
  · intro h
    refine ⟨hy,fun B hB => ?_⟩
    obtain ⟨e,he,hu,hv⟩ := block_seed G hB
    exact (retainedShore_iff_block G hB (hx he) hu hv).mp (h e he)

end BoundedWeights.Graph
