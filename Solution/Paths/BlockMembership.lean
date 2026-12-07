module

public import Solution.Paths.QuotientCycles
import Solution.Paths.QuotientEars
import Solution.Paths.SparseBlockCore

/-! Detect the block of an adjacent quotient pair by connectivity under one vertex deletion. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def quotientReach (X : Edges G) (C : Groups G) (u v : Shore G) : Prop :=
  ∃ p : (G.quotientGraph X).Walk u v, p.IsPath ∧ ∀ w ∈ p.support, w ∈ C

lemma quotientReach_mono {X : Edges G} {C D : Groups G} {u v : Shore G}
    (hCD : C ⊆ D) (h : G.quotientReach X C u v) : G.quotientReach X D u v := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p,hp,fun a ha => hCD (hs a ha)⟩

lemma outside_component_one_attachment {P X : Edges G} {B Z : Groups G}
    (hB : G.block P X B) (hZ : Z ⊆ G.components P \ B) (hconn : G.qConnected X Z)
    {a b : Shore G} (ha : a ∈ B) (hb : b ∈ B)
    (hA : ∃ u ∈ Z, G.adjacent X a u) (hB' : ∃ v ∈ Z, G.adjacent X v b) : a = b := by
  classical
  by_contra hab
  obtain ⟨u,hu,hau⟩ := hA
  obtain ⟨v,hv,hvb⟩ := hB'
  have hDis : Disjoint Z B := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hZ hz)).2
  obtain ⟨p,hp,hlen,hpU,hpI⟩ := quotient_ear_of_attachments G hconn hDis ha hb hab hu hv hau hvb
  have hpV : ∀ w ∈ p.support, w ∈ G.components P := fun w hw =>
    (mem_union.mp (hpU w hw)).elim (fun h => hB.1 h) (fun h => (mem_sdiff.mp (hZ h)).1)
  obtain ⟨D,hDP,hBD,Y,hYX,_,hcore,_⟩ :=
    extend_block_core_along_ear G hB.2.1 hB.1 Subset.rfl ha hb hab p hp hlen hpV hpI
  exact hBD.ne (hB.2.2 D hDP hBD.subset ⟨hcore.1,qConnected_mono G hYX hcore.2.1,
    fun c hc => qConnected_mono G hYX (hcore.2.2 c hc)⟩)

/-- A member survives every deletion other than its own and can reach a surviving seed. -/
theorem block_membership_iff {P X : Edges G} {B : Groups G} (hB : G.block P X B)
    {u v w : Shore G} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v)
    (hw : w ∈ G.components P) :
    w ∈ B ↔ ∀ d ∈ G.components P, w ≠ d →
      G.quotientReach X ((G.components P).erase d) w u ∨ G.quotientReach X ((G.components P).erase d) w v := by
  classical
  constructor
  · intro h d _ hwd
    have hconn := qBlockCore_erase G hB.2.1 d
    have hSub : B.erase d ⊆ (G.components P).erase d := erase_subset_erase _ hB.1
    have hw' := mem_erase.mpr ⟨hwd,h⟩
    by_cases hud : u = d
    · have hvd : v ≠ d := fun hvd => huv (hud.trans hvd.symm)
      exact Or.inr (quotientReach_mono G hSub (exists_quotient_path G hconn hw' (mem_erase.mpr ⟨hvd,hv⟩)))
    · exact Or.inl (quotientReach_mono G hSub (exists_quotient_path G hconn hw' (mem_erase.mpr ⟨hud,hu⟩)))
  · intro h
    by_contra hn
    obtain ⟨Z,hZ,hwZ,hconn,hclosed⟩ := exists_closed_qConnected G (X := X)
      (show w ∈ G.components P \ B from mem_sdiff.mpr ⟨hw,hn⟩)
    have hdel : ∃ d ∈ B, ∀ a ∈ B, a ≠ d → ∀ z ∈ Z, ¬ G.adjacent X z a := by
      by_cases hAtt : ∃ a ∈ B, ∃ z ∈ Z, G.adjacent X z a
      · obtain ⟨d,hd,z,hz,hza⟩ := hAtt
        exact ⟨d,hd,fun a ha had p hp hpa => had
          (outside_component_one_attachment G hB hZ hconn ha hd ⟨p,hp,adjacent_symm G hpa⟩ ⟨z,hz,hza⟩)⟩
      · exact ⟨u,hu,fun a ha _ z hz hza => hAtt ⟨a,ha,z,hz,hza⟩⟩
    obtain ⟨d,hd,hBoundary⟩ := hdel
    have hwd : w ≠ d := fun h => hn (h.symm ▸ hd)
    have hNone (a : Shore G) (ha : a ∈ B) : ¬ G.quotientReach X ((G.components P).erase d) w a := by
      rintro ⟨p,_,hSupport⟩
      have haZ : a ∉ Z := fun h => (mem_sdiff.mp (hZ h)).2 ha
      obtain ⟨z,hz,b,hb,hzZ,hbZ,hzb⟩ := qConnected_crossing G (qConnected_walk G p) Z
        ⟨w,List.mem_toFinset.mpr p.start_mem_support,hwZ⟩ ⟨a,List.mem_toFinset.mpr p.end_mem_support,haZ⟩
      have hbS := mem_erase.mp (hSupport b (List.mem_toFinset.mp hb))
      have hbB : b ∈ B := by
        by_contra hbB
        exact hbZ (hclosed z hzZ b (mem_sdiff.mpr ⟨hbS.2,hbB⟩) hzb)
      exact hBoundary b hbB hbS.1 z hzZ hzb
    exact (h d (hB.1 hd) hwd).elim (hNone u hu) (hNone v hv)

/-- A quotient subset is connected exactly when every pair has an induced path. -/
theorem qConnected_iff_quotientReach (X : Edges G) (B : Groups G) :
    G.qConnected X B ↔ ∀ u ∈ B, ∀ v ∈ B, G.quotientReach X B u v := by
  refine ⟨fun h _ hu _ hv => exists_quotient_path G h hu hv,?_⟩
  intro h S hSB hSn hSB'
  obtain ⟨u,hu⟩ := hSn
  obtain ⟨v,hv,hvS⟩ := not_subset.mp (fun h => hSB' (Subset.antisymm hSB h))
  obtain ⟨p,_,hp⟩ := h u (hSB hu) v hv
  obtain ⟨a,ha,b,hb,haS,hbS,hab⟩ := qConnected_crossing G (qConnected_walk G p) S
    ⟨u,List.mem_toFinset.mpr p.start_mem_support,hu⟩ ⟨v,List.mem_toFinset.mpr p.end_mem_support,hvS⟩
  exact ⟨a,haS,b,mem_sdiff.mpr ⟨hp b (List.mem_toFinset.mp hb),hbS⟩,hab⟩

end BoundedWeights.Graph
