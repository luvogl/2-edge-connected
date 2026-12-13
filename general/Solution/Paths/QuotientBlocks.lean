module

public import Solution.Paths.BlockDefinitions
import Solution.Graph.Connectivity

/-! Connected sets and maximal blocks in the quotient by path components. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS.Graph

variable (G : Graph)

lemma adjacent_symm {X : Edges G} {u v : Shore G} (h : G.adjacent X u v) : G.adjacent X v u := by
  obtain ⟨hn,e,he,b,hu,hv⟩ := h
  refine ⟨Ne.symm hn,e,he,!b,?_,?_⟩
  · cases b <;> simpa [arcEnds] using hv
  · cases b <;> simpa [arcEnds] using hu

lemma qConnected_mono {X Y : Edges G} (hXY : X ⊆ Y) {B : Groups G} (hB : G.qConnected X B) :
    G.qConnected Y B := by
  intro S hSB hS hn
  obtain ⟨u,hu,v,hv,hd,e,he,h⟩ := hB S hSB hS hn
  exact ⟨u,hu,v,hv,hd,e,hXY he,h⟩

lemma qConnected_singleton (X : Edges G) (v : Shore G) : G.qConnected X {v} := by
  intro S hs hn hne
  obtain ⟨w,hw⟩ := hn
  have h : w = v := mem_singleton.mp (hs hw)
  exact (hne (Subset.antisymm hs (singleton_subset_iff.mpr (h ▸ hw)))).elim

/-- A nonempty proper intersection yields an adjacency across the shore. -/
lemma qConnected_crossing {X : Edges G} {B : Groups G} (hB : G.qConnected X B) (S : Groups G)
    (hin : ∃ u ∈ B, u ∈ S) (hout : ∃ v ∈ B, v ∉ S) :
    ∃ u ∈ B, ∃ v ∈ B, u ∈ S ∧ v ∉ S ∧ G.adjacent X u v := by
  classical
  obtain ⟨u,hu,hus⟩ := hin
  obtain ⟨v,hv,hvs⟩ := hout
  obtain ⟨a,ha,b,hb,hab⟩ := hB (B ∩ S) inter_subset_left ⟨u,mem_inter.mpr ⟨hu,hus⟩⟩
    (fun h => hvs ((mem_inter.mp (h.symm ▸ hv)).2))
  exact ⟨a,(mem_inter.mp ha).1,b,(mem_sdiff.mp hb).1,(mem_inter.mp ha).2,
    fun ht => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,ht⟩),hab⟩

lemma qConnected_union {X : Edges G} {A B : Groups G} (hA : G.qConnected X A) (hB : G.qConnected X B)
    (hAB : (A ∩ B).Nonempty) : G.qConnected X (A ∪ B) := by
  classical
  obtain ⟨w,hw⟩ := hAB
  obtain ⟨hwA,hwB⟩ := mem_inter.mp hw
  intro S hS hSn hne
  by_contra hn
  have noCross : ∀ u ∈ S, ∀ v ∈ A ∪ B, v ∉ S → ¬ G.adjacent X u v := by
    intro u hu v hv hvs hadj
    exact hn ⟨u,hu,v,mem_sdiff.mpr ⟨hv,hvs⟩,hadj⟩
  have hclosed (C : Groups G) (hC : G.qConnected X C) (hc : C ⊆ A ∪ B) (hwC : w ∈ C) (v : Shore G)
      (hv : v ∈ C) : v ∈ S ↔ w ∈ S := by
    constructor
    · intro hvs
      by_contra hws
      obtain ⟨u,hu,u',hu',hus,hu's,h⟩ := qConnected_crossing G hC S ⟨v,hv,hvs⟩ ⟨w,hwC,hws⟩
      exact noCross u hus u' (hc hu') hu's h
    · intro hws
      by_contra hvs
      obtain ⟨u,hu,u',hu',hus,hu's,h⟩ := qConnected_crossing G hC S ⟨w,hwC,hws⟩ ⟨v,hv,hvs⟩
      exact noCross u hus u' (hc hu') hu's h
  have hv (v : Shore G) (hv : v ∈ A ∪ B) : v ∈ S ↔ w ∈ S :=
    (mem_union.mp hv).elim (hclosed A hA subset_union_left hwA v) (hclosed B hB subset_union_right hwB v)
  obtain ⟨v,hvS⟩ := hSn
  have hwS := (hv v (hS hvS)).mp hvS
  exact hne (Subset.antisymm hS (fun v h => (hv v h).mpr hwS))

lemma qBlockCore_pair {X : Edges G} {u v : Shore G} (h : G.adjacent X u v) :
    G.qBlockCore X {u,v} := by
  classical
  have hn := h.1
  refine ⟨by simp [card_pair hn], ?_, ?_⟩
  · intro S hS hSn hne
    obtain ⟨p,hp⟩ := hSn
    have hp' : p = u ∨ p = v := by simpa using hS hp
    rcases hp' with hpu | hpv
    · have hu : u ∈ S := hpu ▸ hp
      have hv : v ∉ S := fun hv => hne (Subset.antisymm hS (insert_subset hu (singleton_subset_iff.mpr hv)))
      exact ⟨u,hu,v,by simp [hv],h⟩
    · have hv : v ∈ S := hpv ▸ hp
      have hu : u ∉ S := fun hu => hne (Subset.antisymm hS (insert_subset hu (singleton_subset_iff.mpr hv)))
      exact ⟨v,hv,u,by simp [hu],adjacent_symm G h⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with hp | hp
    · rw [hp]
      simpa [hn] using qConnected_singleton G X v
    · rw [hp]
      have he : ({u,v} : Groups G).erase v = {u} := by
        ext w
        simp only [mem_erase,mem_insert,mem_singleton]
        exact ⟨fun h => h.2.resolve_right h.1,fun h => ⟨h ▸ hn,Or.inl h⟩⟩
      rw [he]
      exact qConnected_singleton G X u

lemma qBlockCore_union {X : Edges G} {A B : Groups G} (hA : G.qBlockCore X A) (hB : G.qBlockCore X B)
    (hAB : 2 ≤ (A ∩ B).card) : G.qBlockCore X (A ∪ B) := by
  classical
  refine ⟨hA.1.trans (card_le_card subset_union_left), qConnected_union G hA.2.1 hB.2.1
    (card_pos.mp (by omega)),?_⟩
  intro v hv
  have hdel (C : Groups G) (hC : G.qBlockCore X C) : G.qConnected X (C.erase v) := by
    by_cases hvC : v ∈ C
    · exact hC.2.2 v hvC
    · rw [erase_eq_of_notMem hvC]
      exact hC.2.1
  have hmeet : ((A ∩ B).erase v).Nonempty := by
    by_cases hv' : v ∈ A ∩ B
    · exact card_pos.mp (by rw [card_erase_of_mem hv']; omega)
    · exact card_pos.mp (by rw [erase_eq_of_notMem hv']; omega)
  have heq : (A ∪ B).erase v = A.erase v ∪ B.erase v := by
    ext w
    simp only [mem_erase,mem_union]
    tauto
  rw [heq]
  apply qConnected_union G (hdel A hA) (hdel B hB)
  obtain ⟨w,hw⟩ := hmeet
  simp only [mem_erase,mem_inter] at hw
  exact ⟨w,mem_inter.mpr ⟨mem_erase.mpr ⟨hw.1,hw.2.1⟩,mem_erase.mpr ⟨hw.1,hw.2.2⟩⟩⟩

lemma exists_block_superset {P X : Edges G} {B : Groups G} (hB : B ⊆ G.components P)
    (hcore : G.qBlockCore X B) : ∃ D, G.block P X D ∧ B ⊆ D := by
  classical
  let choices := (G.components P).powerset.filter (fun D => B ⊆ D ∧ G.qBlockCore X D)
  have hn : choices.Nonempty := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr hB,Subset.rfl,hcore⟩⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image choices card hn
  obtain ⟨hDP,hBD,hDc⟩ := mem_filter.mp hD
  refine ⟨D,⟨mem_powerset.mp hDP,hDc,?_⟩,hBD⟩
  intro E hE hDE hEc
  have he : E ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr hE,hBD.trans hDE,hEc⟩
  exact eq_of_subset_of_card_le hDE (hmax E he)

lemma block_of_adjacent {P X : Edges G} {u v : Shore G}
    (hu : u ∈ G.components P) (hv : v ∈ G.components P) (hadj : G.adjacent X u v) :
    ∃ B, G.block P X B ∧ u ∈ B ∧ v ∈ B := by
  obtain ⟨B,hB,hsub⟩ := exists_block_superset G (P := P)
    (insert_subset hu (singleton_subset_iff.mpr hv)) (qBlockCore_pair G hadj)
  exact ⟨B,hB,hsub (by simp),hsub (by simp)⟩

lemma qBlockCore_erase {X : Edges G} {B : Groups G} (hB : G.qBlockCore X B) (v : Shore G) :
    G.qConnected X (B.erase v) := by
  by_cases hv : v ∈ B
  · exact hB.2.2 v hv
  · rw [erase_eq_of_notMem hv]
    exact hB.2.1

lemma subset_closed_connected {X : Edges G} {A Z D : Groups G}
    (hz : ∀ a ∈ Z, ∀ b ∈ A, G.adjacent X a b → b ∈ Z)
    (hD : D ⊆ A) (hc : G.qConnected X D) (hDZ : (D ∩ Z).Nonempty) : D ⊆ Z := by
  obtain ⟨u,hu⟩ := hDZ
  intro w hw
  by_contra hn
  obtain ⟨a,_,b,hb,haZ,hbZ,hab⟩ :=
    qConnected_crossing G hc Z ⟨u,(mem_inter.mp hu).1,(mem_inter.mp hu).2⟩ ⟨w,hw,hn⟩
  exact hbZ (hz a haZ b (hD hb) hab)

/-- A component of the quotient induced by any finite set of shores. -/
lemma exists_closed_qConnected {X : Edges G} {A : Groups G} {u : Shore G} (hu : u ∈ A) :
    ∃ Z ⊆ A, u ∈ Z ∧ G.qConnected X Z ∧ ∀ a ∈ Z, ∀ b ∈ A, G.adjacent X a b → b ∈ Z := by
  classical
  let choices := A.powerset.filter (fun Z => u ∈ Z ∧ G.qConnected X Z)
  have hn : choices.Nonempty := ⟨{u},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu),
    mem_singleton_self _,qConnected_singleton G X u⟩⟩
  obtain ⟨Z,hZ,hmax⟩ := exists_max_image choices card hn
  obtain ⟨hZA,huZ,hconn⟩ := mem_filter.mp hZ
  have hZA := mem_powerset.mp hZA
  refine ⟨Z,hZA,huZ,hconn,?_⟩
  intro a ha b hb hab
  let R := ({a,b} : Groups G)
  have hU : Z ∪ R ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hZA (insert_subset (hZA ha) (singleton_subset_iff.mpr hb))),
      mem_union_left _ huZ,?_⟩
    exact qConnected_union G hconn (qBlockCore_pair G hab).2.1 ⟨a,mem_inter.mpr ⟨ha,mem_insert_self _ _⟩⟩
  have heq : Z = Z ∪ R := eq_of_subset_of_card_le subset_union_left (hmax _ hU)
  exact heq.symm ▸ mem_union_right Z (by simp [R] : b ∈ R)

lemma retained_connected_without {P X Y : Edges G} (hy : G.retained P X Y) {v : Shore G} {Z : Groups G}
    (hZ : Z ⊆ (G.components P).erase v) (hconn : G.qConnected X Z)
    (hclosed : ∀ a ∈ Z, ∀ b ∈ (G.components P).erase v, G.adjacent X a b → b ∈ Z) :
    G.qConnected Y Z := by
  intro S hSZ hS hne
  obtain ⟨a,ha,b,hb,hab⟩ := hconn S hSZ hS hne
  have haZ := hSZ ha
  have ⟨hbZ,hbS⟩ := mem_sdiff.mp hb
  obtain ⟨D,hD,haD,hbD⟩ :=
    block_of_adjacent G (mem_erase.mp (hZ haZ)).2 (mem_erase.mp (hZ hbZ)).2 hab
  have ha' : a ∈ D.erase v := mem_erase.mpr ⟨(mem_erase.mp (hZ haZ)).1,haD⟩
  have hb' : b ∈ D.erase v := mem_erase.mpr ⟨(mem_erase.mp (hZ hbZ)).1,hbD⟩
  have hDZ : D.erase v ⊆ Z := subset_closed_connected G hclosed
    (fun c hc => mem_erase.mpr ⟨(mem_erase.mp hc).1,hD.1 (mem_erase.mp hc).2⟩)
    (qBlockCore_erase G hD.2.1 v) ⟨a,mem_inter.mpr ⟨ha',haZ⟩⟩
  obtain ⟨c,_,d,hd,hcS,hdS,hcd⟩ := qConnected_crossing G (qBlockCore_erase G (hy.2 D hD).1 v) S
    ⟨a,ha',ha⟩ ⟨b,hb',hbS⟩
  exact ⟨c,hcS,d,mem_sdiff.mpr ⟨hDZ hd,hdS⟩,hcd⟩

end WeightedECSS.Graph
