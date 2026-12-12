module

public import Solution.Graph.Parity
import Solution.Graph.Connectivity
import Solution.Graph.EvenPieces
import Solution.Graph.ParityPaths

/-! Exchange arguments for minimum joins and the choice of a terminal cut. -/

public section
noncomputable section
open Finset
open scoped symmDiff
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

@[expose] def joinWeight (c : E G → ℕ) (J : Edges G) : ℕ := ∑ e ∈ J, c e

@[expose] def minJoin (A : Edges G) (T : Shore G) (c : E G → ℕ) (J : Edges G) : Prop :=
  J ⊆ A ∧ G.odd J = T ∧
    ∀ J' ⊆ A, G.odd J' = T → G.joinWeight c J ≤ G.joinWeight c J'

lemma exists_minJoin {A : Edges G} {T : Shore G} (c : E G → ℕ) {J : Edges G} (hJA : J ⊆ A)
    (hJ : G.odd J = T) : ∃ K, G.minJoin A T c K := by
  classical
  let candidates := A.powerset.filter fun L => G.odd L = T
  have h : J ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr hJA,hJ⟩
  obtain ⟨K,hK,hmin⟩ := exists_min_image candidates (G.joinWeight c) ⟨J,h⟩
  exact ⟨K,mem_powerset.mp (mem_filter.mp hK).1,(mem_filter.mp hK).2,
    fun L hL ho => hmin L (mem_filter.mpr ⟨mem_powerset.mpr hL,ho⟩)⟩

lemma joinWeight_erase_add (c : E G → ℕ) {J : Edges G} {e : E G} (he : e ∈ J) :
    G.joinWeight c (J.erase e) + c e = G.joinWeight c J := sum_erase_add _ _ he

private lemma weight_indicator (c : E G → ℕ) (A : Edges G) :
    G.joinWeight c A = ∑ e, if e ∈ A then c e else 0 := by
  classical
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

lemma joinWeight_toggle (c : E G → ℕ) (J C : Edges G) :
    G.joinWeight c (J ∆ C) + G.joinWeight c (J ∩ C) =
      G.joinWeight c J + G.joinWeight c (C \ J) := by
  classical
  simp only [weight_indicator,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hj : e ∈ J <;> by_cases hc : e ∈ C <;> simp [mem_symmDiff,hj,hc]

private lemma weight_toggle_both (c : E G → ℕ) {J D C : Edges G} (hC : C ⊆ J ∆ D) :
    G.joinWeight c (J ∆ C) + G.joinWeight c (D ∆ C) = G.joinWeight c J + G.joinWeight c D := by
  classical
  simp only [weight_indicator,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hc : e ∈ C
  · rcases mem_symmDiff.mp (hC hc) with ⟨hJ,hD⟩ | ⟨hD,hJ⟩ <;>
      simp [mem_symmDiff,hc,hJ,hD]
  · simp [mem_symmDiff,hc]

lemma odd_erase (J : Edges G) (e : E G) (he : e ∈ J) :
    G.odd (J.erase e) = G.odd J ∆ ({(G.ends e).1} ∆ {(G.ends e).2}) := by
  classical
  rw [← sdiff_singleton_eq_erase, odd_sdiff_of_subset G (singleton_subset_iff.mpr he),odd_singleton_xor G]

set_option maxHeartbeats 800000 in
/-- With strictly positive costs, some terminal has degree one in every minimum join. -/
theorem exists_common_join_leaf {A : Edges G} {T : Shore G} (c : E G → ℕ)
    (hc : ∀ e ∈ A, 0 < c e) (hT : T.Nonempty) {J : Edges G} (hJ : G.minJoin A T c J) :
    ∃ a ∈ T, ∀ K, G.minJoin A T c K → G.degree K a = 1 := by
  classical
  let flip (a b : V G) : Shore G := ({a} : Shore G) ∆ {b}
  let candidates := A.powerset.filter fun D => ∃ a b : V G, G.odd D = T ∆ flip a b
  obtain ⟨t,ht⟩ := hT
  have hJmem : J ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr hJ.1,t,t,by simp [flip,hJ.2.1,Finset.symmDiff_def]⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image candidates (G.joinWeight c) ⟨J,hJmem⟩
  obtain ⟨hDA,a,b,hDodd⟩ := mem_filter.mp hD
  have hDA := mem_powerset.mp hDA
  have hlt : G.joinWeight c D < G.joinWeight c J := by
    have hJne : J.Nonempty := by
      by_contra h
      have he : J = ∅ := not_nonempty_iff_eq_empty.mp h
      have hT0 : T = ∅ := hJ.2.1.symm.trans (by simp [he,odd_empty])
      exact notMem_empty t (hT0 ▸ ht)
    obtain ⟨e,he⟩ := hJne
    have hE : J.erase e ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hJ.1),(G.ends e).1,(G.ends e).2,?_⟩
      rw [odd_erase G J e he,hJ.2.1]
    have hle := hmin _ hE
    have hcost := joinWeight_erase_add G c he
    have hpos := hc e (hJ.1 he)
    omega
  have hab : a ≠ b := by
    intro he
    have ho : G.odd D = T := by simpa [flip,he,Finset.symmDiff_def] using hDodd
    exact (not_le_of_gt hlt) (hJ.2.2 D hDA ho)
  have leaf (K : Edges G) (hK : G.minJoin A T c K) : G.degree K a = 1 := by
    let U := K ∆ D
    have hU : G.odd U = flip a b := by
      simp only [U,odd_symmDiff,hK.2.1,hDodd,← symmDiff_assoc,symmDiff_self,bot_symmDiff]
    obtain ⟨P,hP,hdeg,hOddP,_⟩ := exists_parity_path G (joined_of_two_odd G hab hU)
    have hPa : G.degree P a = 1 := by
      have ha : a ∈ G.odd P := by simp [hOddP,mem_symmDiff,hab]
      have h := Nat.odd_iff.mp ((mem_odd_iff G P a).mp ha)
      have := hdeg a
      omega
    let C := U \ P
    have hCU : C ⊆ U := sdiff_subset
    have hCA : C ⊆ A := hCU.trans (symmDiff_subset_union.trans (union_subset hK.1 hDA))
    have hC : G.odd C = ∅ := by rw [show C = U \ P from rfl,odd_sdiff_of_subset G hP,hU,hOddP]; simp [flip]
    let L := D ∆ C
    have hL : L ⊆ A := symmDiff_subset_union.trans (union_subset hDA hCA)
    have hLo : G.odd L = T ∆ flip a b := by simp [L,odd_symmDiff,hDodd,hC]
    have hLw : G.joinWeight c L = G.joinWeight c D := by
      have hKle := hK.2.2 (K ∆ C) (symmDiff_subset_union.trans (union_subset hK.1 hCA))
        (by simp [odd_symmDiff,hK.2.1,hC])
      have hLle := hmin L (mem_filter.mpr ⟨mem_powerset.mpr hL,a,b,hLo⟩)
      have heq := weight_toggle_both G c hCU
      change G.joinWeight c (K ∆ C) + G.joinWeight c L = G.joinWeight c K + G.joinWeight c D at heq
      omega
    have hlCut : G.cut L {a} = ∅ := by
      by_contra h
      obtain ⟨f,hf⟩ := nonempty_iff_ne_empty.mpr h
      obtain ⟨hfL,hcross⟩ := (mem_cut_iff G _ _ _).mp hf
      have hex : ∃ a' : V G, ({(G.ends f).1} : Shore G) ∆ {(G.ends f).2} = flip a a' := by
        by_cases ha : (G.ends f).1 = a
        · exact ⟨_,by rw [ha]⟩
        · have hb : (G.ends f).2 = a := by
            by_contra hn
            exact hcross (by simp [ha,hn])
          exact ⟨_,by simpa [flip,hb] using symmDiff_comm ({(G.ends f).1} : Shore G) {a}⟩
      obtain ⟨a',ha'⟩ := hex
      have hO : G.odd (L.erase f) = T ∆ flip a' b := by
        rw [odd_erase G L f hfL,hLo,ha',symmDiff_assoc]
        dsimp only [flip]
        rw [symmDiff_symmDiff_symmDiff_comm,symmDiff_self,bot_symmDiff,
          symmDiff_comm ({b} : Shore G) {a'}]
      have hle := hmin (L.erase f)
        (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hL),a',b,hO⟩)
      have hSum := joinWeight_erase_add G c hfL
      have hpos := hc f (hL hfL)
      omega
    have hLP : L = K ∆ P := by
      ext e
      have h : e ∈ P → e ∈ U := fun he => hP he
      simp only [U,L,C,mem_symmDiff,mem_sdiff] at h ⊢
      by_cases hK : e ∈ K <;> by_cases hD : e ∈ D <;> by_cases hP : e ∈ P <;>
        simp [hK,hD,hP] at h ⊢
    rw [hLP,cut_symmDiff,symmDiff_eq_empty] at hlCut
    exact congrArg card hlCut |>.trans hPa
  have ha : a ∈ T := by
    rw [← hJ.2.1,mem_odd_iff,leaf J hJ]
    decide
  exact ⟨a,ha,leaf⟩

end BoundedWeights.Graph
