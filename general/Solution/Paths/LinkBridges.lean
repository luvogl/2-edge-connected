module

public import Solution.Paths.BlockDefinitions
import Solution.Graph.ComponentEdges
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Paths.NeighborGroups
import Solution.Paths.QuotientBlocks

/-! Link bridges are exactly the bridges of the quotient supported by a single label. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace WeightedECSS

open Graph
variable (G : Graph)

private lemma exterior_components_ne {P : Edges G} {e : E G} (he : e ∈ G.exterior P) :
    G.component P (G.ends e).1 ≠ G.component P (G.ends e).2 := by
  classical
  exact fun h => (mem_filter.mp he).2 ((component_eq_iff G _ _ _).mp h)

private lemma exterior_notMem {P : Edges G} {e : E G} (he : e ∈ G.exterior P) : e ∉ P := by
  classical
  exact fun h => (mem_filter.mp he).2 (joined_of_mem G h)

private lemma cut_of_link_bridge {P A : Edges G} {e : E G} (he : e ∉ P) (hb : G.bridge (P ∪ A) e) :
    ∃ S, G.separates S (G.ends e).1 (G.ends e).2 ∧ G.cut P S = ∅ ∧ G.cut A S = {e} := by
  obtain ⟨S,hS,hcut⟩ := bridge_cut G hb
  have hP : G.cut P S = ∅ := eq_empty_iff_forall_notMem.mpr fun f hf => by
    have hfe : f = e := mem_singleton.mp (hcut ▸ cut_mono G subset_union_left S hf)
    exact he (hfe ▸ ((mem_cut_iff G _ _ _).mp hf).1)
  rw [cut_union,hP,empty_union] at hcut
  exact ⟨S,hS,hP,hcut⟩

private def componentSide (P : Edges G) (S : Shore G) : Groups G := by
  classical
  exact (G.components P).filter (fun C => ∃ u ∈ C, u ∈ S)

private lemma mem_componentSide_iff {P : Edges G} {S : Shore G} (hP : G.cut P S = ∅)
    {u : V G} {C : Shore G} (hC : C ∈ G.components P) (hu : u ∈ C) :
    C ∈ componentSide G P S ↔ u ∈ S := by
  constructor
  · intro h
    obtain ⟨_,w,hw,hwS⟩ := mem_filter.mp h
    have hj := joined_mono G (fun e he => ((mem_componentEdges G).mp he).1)
      (joined_componentEdges_of_mem G hC hu hw)
    exact ((joined_iff G _ _ _).mp hj S hP).mpr hwS
  · exact fun h => mem_filter.mpr ⟨hC,u,hu,h⟩

private lemma crossing_link_in_group {P A : Edges G} {S : Shore G} (hP : G.cut P S = ∅)
    {B : Groups G} (hB : B ⊆ G.components P) (hConn : G.qConnected A B)
    (hin : ∃ C ∈ B, C ∈ componentSide G P S) (hout : ∃ D ∈ B, D ∉ componentSide G P S) :
    ∃ f ∈ G.cut A S, G.component P (G.ends f).1 ∈ B ∧ G.component P (G.ends f).2 ∈ B := by
  obtain ⟨C,hC,D,hD,hCS,hDS,_,f,hf,d,hhead,htail⟩ :=
    qConnected_crossing G hConn (componentSide G P S) hin hout
  have hs := (mem_componentSide_iff G hP (hB hC) hhead).mp hCS
  have ht := fun h => hDS ((mem_componentSide_iff G hP (hB hD) htail).mpr h)
  have hC' := component_eq_of_mem G (hB hC) hhead
  have hD' := component_eq_of_mem G (hB hD) htail
  refine ⟨f,(mem_cut_iff G _ _ _).mpr ⟨hf,?_⟩,?_⟩
  · cases d <;> simp [arcEnds] at hs ht
    · exact fun h => ht (h.mp hs)
    · exact fun h => ht (h.mpr hs)
  · cases d <;> simp [arcEnds] at hC' hD'
    · exact ⟨hC'.symm ▸ hC,hD'.symm ▸ hD⟩
    · exact ⟨hD'.symm ▸ hD,hC'.symm ▸ hC⟩

private lemma retained_link_bridge_reverse (P X Y : Edges G) (hp : G.paths P)
    (hx : X ⊆ G.exterior P) (hy : G.retained P X Y)
    {e : E G} (he : e ∈ Y) (hb : G.bridge (P ∪ Y) e) : G.bridge (P ∪ X) e := by
  classical
  let v := G.component P (G.ends e).1
  let w := G.component P (G.ends e).2
  have heX := hy.1 he
  have hvw : v ≠ w := exterior_components_ne G (hx heX)
  have hVP : v ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
  have hWP : w ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
  have hv₁ : (G.ends e).1 ∈ v := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have hw₂ : (G.ends e).2 ∈ w := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  obtain ⟨S,hS,hP,hY⟩ := cut_of_link_bridge G (exterior_notMem G (hx heX)) hb
  let K := componentSide G P S
  have hvK : v ∈ K := (mem_componentSide_iff G hP hVP hv₁).mpr hS.1
  have hwK : w ∉ K := fun h => hS.2 ((mem_componentSide_iff G hP hWP hw₂).mp h)
  have hAdj : G.adjacent X v w := ⟨hvw,e,heX,false,hv₁,hw₂⟩
  obtain ⟨Z,hZ,hwZ,hConn,hClosed⟩ := exists_closed_qConnected G (X := X)
    (mem_erase.mpr ⟨Ne.symm hvw,hWP⟩ : w ∈ (G.components P).erase v)
  obtain ⟨⟨B,hB,hvB,hmatch⟩,_,_⟩ :=
    neighbor_groups G P X Y hp hx hy v hVP Z ⟨hZ,hConn,⟨w,hwZ,hAdj⟩,hClosed⟩
  have hwB := (hmatch w hAdj hWP).mp hwZ
  have hcY := (hy.2 B hB).1
  have hcross (C : Groups G) (hCB : C ⊆ B) (hc : G.qConnected Y C)
      (hin : ∃ l ∈ C, l ∈ K) (hout : ∃ r ∈ C, r ∉ K) : v ∈ C ∧ w ∈ C := by
    obtain ⟨f,hf,hv',hw'⟩ := crossing_link_in_group G hP (hCB.trans hB.1) hc hin hout
    have hef : f = e := mem_singleton.mp (hY ▸ hf)
    subst f
    exact ⟨hv',hw'⟩
  have hpair : B = {v,w} := by
    refine Subset.antisymm (fun c hc => ?_) (insert_subset hvB (singleton_subset_iff.mpr hwB))
    by_contra hn
    have hcv : c ≠ v := fun h => hn (h.symm ▸ mem_insert_self _ _)
    have hcw : c ≠ w := fun h => hn (h.symm ▸ mem_insert_of_mem (mem_singleton_self w))
    by_cases hcK : c ∈ K
    · have h := hcross (B.erase v) (erase_subset _ _) (hcY.2.2 v hvB)
        ⟨c,mem_erase.mpr ⟨hcv,hc⟩,hcK⟩ ⟨w,mem_erase.mpr ⟨Ne.symm hvw,hwB⟩,hwK⟩
      exact notMem_erase _ _ h.1
    · have h := hcross (B.erase w) (erase_subset _ _) (hcY.2.2 w hwB)
        ⟨v,mem_erase.mpr ⟨hvw,hvB⟩,hvK⟩ ⟨c,mem_erase.mpr ⟨hcw,hc⟩,hcK⟩
      exact notMem_erase _ _ h.2
  let bank (A : Edges G) := A.filter (fun f => (G.ends f).1 ∈ B.biUnion id ∧ (G.ends f).2 ∈ B.biUnion id)
  have hbankY : bank Y ⊆ {e} := by
    intro f hf
    obtain ⟨hfY,h₁,h₂⟩ := mem_filter.mp hf
    let a := G.component P (G.ends f).1
    let b := G.component P (G.ends f).2
    have ha : a ∈ B := (mem_biUnion_components_iff G hB.1 _).mp h₁
    have hb : b ∈ B := (mem_biUnion_components_iff G hB.1 _).mp h₂
    have hn : a ≠ b := exterior_components_ne G (hx (hy.1 hfY))
    have haS : a ∈ K ↔ (G.ends f).1 ∈ S := mem_componentSide_iff G hP (hB.1 ha)
      ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))
    have hbS : b ∈ K ↔ (G.ends f).2 ∈ S := mem_componentSide_iff G hP (hB.1 hb)
      ((mem_component_iff G _ _ _).mpr (joined_refl G _ _))
    have hdiff : ¬ (a ∈ K ↔ b ∈ K) := by
      rw [hpair,mem_insert,mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] at hn ⊢
      · exact (hn rfl).elim
      · exact fun h => hwK (h.mp hvK)
      · exact fun h => hwK (h.mpr hvK)
      · exact (hn rfl).elim
    have hcf : f ∈ G.cut Y S := (mem_cut_iff G _ _ _).mpr ⟨hfY,
      fun h => hdiff (haS.trans (h.trans hbS.symm))⟩
    exact hY ▸ hcf
  have hXcard : (bank X).card ≤ 1 := by
    by_contra hn
    have hBcard : B.card = 2 := by rw [hpair,card_pair hvw]
    have h := (hy.2 B hB).2.2 hBcard (show 2 ≤ (bank X).card by omega)
    have hle := card_le_card hbankY
    change 2 ≤ (bank Y).card at h
    rw [card_singleton] at hle
    omega
  have heBank : e ∈ bank X := mem_filter.mpr ⟨heX,
    (mem_biUnion_components_iff G hB.1 _).mpr hvB,(mem_biUnion_components_iff G hB.1 _).mpr hwB⟩
  have hbankX : bank X ⊆ {e} := fun f hf => mem_singleton.mpr
    (card_le_one.mp hXcard f hf e heBank)
  let T := Z.biUnion id
  have hZP := hZ.trans (erase_subset v (G.components P))
  have hvZ : v ∉ Z := fun h => (mem_erase.mp (hZ h)).1 rfl
  have hPT : G.cut P T = ∅ := by
    rw [cut_eq_empty_iff]
    intro f hf
    have h := (component_eq_iff G _ _ _).mpr (joined_of_mem G hf)
    rw [mem_biUnion_components_iff G hZP,mem_biUnion_components_iff G hZP,h]
  have hXT : G.cut X T = {e} := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfX,hcross⟩ := (mem_cut_iff G _ _ _).mp hf
      let a := G.component P (G.ends f).1
      let b := G.component P (G.ends f).2
      have haP : a ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
      have hbP : b ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
      have hab : G.adjacent X a b := ⟨exterior_components_ne G (hx hfX),f,hfX,false,
        (mem_component_iff G _ _ _).mpr (joined_refl G _ _),(mem_component_iff G _ _ _).mpr (joined_refl G _ _)⟩
      have habZ : ¬ (a ∈ Z ↔ b ∈ Z) := fun h =>
        hcross ((mem_biUnion_components_iff G hZP _).trans (h.trans (mem_biUnion_components_iff G hZP _).symm))
      have hBoth (i j : Shore G) (hi : i ∈ Z) (hj : j ∉ Z) (hjP : j ∈ G.components P)
          (hij : G.adjacent X i j) : i ∈ B ∧ j ∈ B := by
        have hjv : j = v := by
          by_contra hn
          exact hj (hClosed i hi j (mem_erase.mpr ⟨hn,hjP⟩) hij)
        subst j
        exact ⟨(hmatch i (adjacent_symm G hij) (hZP hi)).mp hi,hvB⟩
      have hAB : a ∈ B ∧ b ∈ B := by
        by_cases ha : a ∈ Z
        · exact hBoth a b ha (fun hb => habZ (iff_of_true ha hb)) hbP hab
        · by_cases hb : b ∈ Z
          · exact (hBoth b a hb ha haP (adjacent_symm G hab)).symm
          · exact (habZ (iff_of_false ha hb)).elim
      exact hbankX (mem_filter.mpr ⟨hfX,
        (mem_biUnion_components_iff G hB.1 _).mpr hAB.1,(mem_biUnion_components_iff G hB.1 _).mpr hAB.2⟩)
    · intro hf
      obtain rfl := mem_singleton.mp hf
      exact (mem_cut_iff G _ _ _).mpr ⟨heX,by
        rw [mem_biUnion_components_iff G hZP,mem_biUnion_components_iff G hZP]
        exact fun h => hvZ (h.mpr hwZ)⟩
  exact bridge_of_single_cut G (by rw [cut_union,hPT,hXT,empty_union])

/-- cl:link-bridges -/
theorem link_bridges (P X Y : Edges G) (hp : G.paths P) (hx : X ⊆ G.exterior P) (hy : G.retained P X Y) :
    (∀ e ∈ Y, G.bridge (P ∪ Y) e ↔ G.bridge (P ∪ X) e) ∧
    ∀ e ∈ X, G.bridge (P ∪ X) e → e ∈ Y := by
  refine ⟨fun e he => ⟨retained_link_bridge_reverse G P X Y hp hx hy he,?_⟩,?_⟩
  · intro h
    exact ⟨mem_union_right _ he, fun hj => h.2 (joined_mono G
      (fun f hf => mem_erase.mpr ⟨(mem_erase.mp hf).1,
        union_subset_union (Subset.rfl : P ⊆ P) hy.1 (mem_erase.mp hf).2⟩) hj)⟩
  · intro e he h
    obtain ⟨S,hS,hP,hX⟩ := cut_of_link_bridge G (exterior_notMem G (hx he)) h
    let v := G.component P (G.ends e).1
    let w := G.component P (G.ends e).2
    have hv : v ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have hw : w ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have h₁ : (G.ends e).1 ∈ v := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have h₂ : (G.ends e).2 ∈ w := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    obtain ⟨B,hB,hvB,hwB⟩ := block_of_adjacent G hv hw ⟨exterior_components_ne G (hx he),e,he,false,h₁,h₂⟩
    obtain ⟨f,hf,_,_⟩ := crossing_link_in_group G hP hB.1 (hy.2 B hB).1.2.1
      ⟨v,hvB,(mem_componentSide_iff G hP hv h₁).mpr hS.1⟩
      ⟨w,hwB,fun h => hS.2 ((mem_componentSide_iff G hP hw h₂).mp h)⟩
    have hfe : f = e := mem_singleton.mp (hX ▸ cut_mono G hy.1 S hf)
    exact hfe ▸ ((mem_cut_iff G _ _ _).mp hf).1

lemma retained_joined_iff {P X Y : Edges G} (hx : X ⊆ G.exterior P) (hy : G.retained P X Y) (u v : V G) :
    G.joined (P ∪ Y) u v ↔ G.joined (P ∪ X) u v := by
  classical
  refine ⟨joined_mono G (union_subset_union Subset.rfl hy.1),?_⟩
  intro h
  rw [joined_iff] at h ⊢
  intro S hcut
  have hP : G.cut P S = ∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
    (eq_empty_iff_forall_notMem.mp hcut) _ (cut_mono G subset_union_left S he)
  have hX : G.cut X S = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨heX,hcross⟩ := (mem_cut_iff G _ _ _).mp he
    let a := G.component P (G.ends e).1
    let b := G.component P (G.ends e).2
    have hAP : a ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have hBP : b ∈ G.components P := (mem_components_iff G _ _).mpr ⟨_,rfl⟩
    have ha : (G.ends e).1 ∈ a := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    have hb : (G.ends e).2 ∈ b := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
    obtain ⟨B,hB,haB,hbB⟩ := block_of_adjacent G hAP hBP ⟨exterior_components_ne G (hx heX),e,heX,false,ha,hb⟩
    have has := mem_componentSide_iff G hP hAP ha
    have hbs := mem_componentSide_iff G hP hBP hb
    let K := componentSide G P S
    have hsplit : ¬ (a ∈ K ↔ b ∈ K) := fun h => hcross (has.symm.trans (h.trans hbs))
    obtain ⟨hpos,hneg⟩ : (∃ C ∈ B, C ∈ K) ∧ (∃ D ∈ B, D ∉ K) := by
      by_cases hak : a ∈ K
      · exact ⟨⟨a,haB,hak⟩,⟨b,hbB,fun hbk => hsplit (iff_of_true hak hbk)⟩⟩
      · by_cases hbk : b ∈ K
        · exact ⟨⟨b,hbB,hbk⟩,⟨a,haB,hak⟩⟩
        · exact (hsplit (iff_of_false hak hbk)).elim
    obtain ⟨f,hf,_,_⟩ := crossing_link_in_group G hP hB.1 (hy.2 B hB).1.2.1 hpos hneg
    exact (eq_empty_iff_forall_notMem.mp hcut) _ (cut_mono G subset_union_right S hf)
  exact h S (by rw [cut_union,hP,hX,empty_union])

end WeightedECSS
