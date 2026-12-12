module

public import Solution.Graph.Parity
import Solution.Graph.Connectivity

/-! Connected vertices admit a path with precisely those odd-degree endpoints. -/

public section
noncomputable section
open Finset
open scoped symmDiff
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

private lemma cut_remove_vertex (A : Edges G) (u : V G) :
    G.cut (A \ G.cut A {u}) {u} = ∅ := by
  classical
  ext e
  simp only [mem_cut_iff,mem_sdiff,notMem_empty,iff_false]
  tauto

private lemma first_path_edge {A : Edges G} {u v : V G} (hne : u ≠ v) (hj : G.joined A u v) :
    ∃ e ∈ G.cut A {u}, ∃ z : V G, u ≠ z ∧
      (G.ends e = (u,z) ∨ G.ends e = (z,u)) ∧ G.joined (A \ G.cut A {u}) z v := by
  classical
  let A₀ := A \ G.cut A {u}
  let Z := G.component A₀ v
  have hvZ : v ∈ Z := (mem_component_iff G _ _ _).mpr (joined_refl G _ _)
  have huZ : u ∉ Z := by
    intro hu
    have h := joined_symm G ((mem_component_iff G _ _ _).mp hu) {u}
      ⟨mem_singleton_self _,fun h => hne (mem_singleton.mp h).symm⟩
    simp [A₀,cut_remove_vertex] at h
  obtain ⟨e,he⟩ := joined_symm G hj Z ⟨hvZ,huZ⟩
  obtain ⟨heA,hcross⟩ := (mem_cut_iff G _ _ _).mp he
  have heU : e ∈ G.cut A {u} := by
    by_contra hn
    have hA₀ : e ∈ A₀ := mem_sdiff.mpr ⟨heA,hn⟩
    have h := (mem_cut_iff G _ _ _).mpr ⟨hA₀,hcross⟩
    rw [show G.cut A₀ Z = ∅ from cut_component G A₀ v] at h
    exact notMem_empty e h
  have hc := ((mem_cut_iff G _ _ _).mp heU).2
  simp only [mem_singleton] at hc
  by_cases h : (G.ends e).1 = u
  · have hne' : (G.ends e).2 ≠ u := fun h₂ => hc (iff_of_true h h₂)
    have hz : (G.ends e).2 ∈ Z := by
      by_contra hZ
      exact hcross (iff_of_false (h.symm ▸ huZ) hZ)
    exact ⟨e,heU,(G.ends e).2,hne'.symm,Or.inl (Prod.ext h rfl),
      joined_symm G ((mem_component_iff G _ _ _).mp hz)⟩
  · have h₂ : (G.ends e).2 = u := by
      by_contra hn
      exact hc (iff_of_false h hn)
    have hz : (G.ends e).1 ∈ Z := by
      by_contra hZ
      exact hcross (iff_of_false hZ (h₂.symm ▸ huZ))
    exact ⟨e,heU,(G.ends e).1,Ne.symm h,Or.inr (Prod.ext rfl h₂),
      joined_symm G ((mem_component_iff G _ _ _).mp hz)⟩

lemma exists_parity_path {A : Edges G} {u v : V G} (hjoin : G.joined A u v) :
    ∃ P ⊆ A, (∀ w, G.degree P w ≤ 2) ∧ G.odd P = ({u} : Shore G) ∆ {v} ∧ (u = v → P = ∅) := by
  classical
  induction A using Finset.strongInduction generalizing u v with
  | H A ih =>
    by_cases huv : u = v
    · subst v
      exact ⟨∅,empty_subset _,fun w => by simp [degree,cut],by simp [odd_empty],fun _ => rfl⟩
    obtain ⟨e,he,z,huz,hends,hzv⟩ := first_path_edge G huv hjoin
    let A₀ := A \ G.cut A {u}
    have heA := ((mem_cut_iff G _ _ _).mp he).1
    have he₀ : e ∉ A₀ := fun h => (mem_sdiff.mp h).2 he
    have hA₀ : A₀ ⊂ A := (ssubset_iff_of_subset sdiff_subset).mpr ⟨e,heA,he₀⟩
    obtain ⟨P,hP,hdeg,hodd,hempty⟩ := ih A₀ hA₀ hzv
    have hne : e ∉ P := fun h => he₀ (hP h)
    have hd0 : G.degree P u = 0 := by
      have h := card_le_card (cut_mono G hP {u})
      rw [show G.cut A₀ {u} = ∅ from cut_remove_vertex G A u,card_empty] at h
      exact Nat.eq_zero_of_le_zero h
    have hd1 : G.degree P z ≤ 1 := by
      by_cases h : z = v
      · rw [hempty h]
        simp [degree,cut]
      · have hz : z ∈ G.odd P := by
          rw [hodd]
          simp [mem_symmDiff,h]
        have hp := Nat.odd_iff.mp ((mem_odd_iff G P z).mp hz)
        have := hdeg z
        omega
    have heEnds : (G.ends e).1 ≠ (G.ends e).2 := by
      rcases hends with h | h <;> rw [h] <;> first | exact huz | exact huz.symm
    have hpair : G.odd {e} = ({u,z} : Shore G) := by
      rw [odd_singleton G e heEnds]
      rcases hends with h | h
      · simp [h]
      · simp [h,pair_comm]
    have hins : insert e P = ({e} : Edges G) ∆ P := by
      rw [Finset.symmDiff_eq_union (disjoint_singleton_left.mpr hne),singleton_union]
    refine ⟨insert e P,insert_subset heA (hP.trans sdiff_subset),?_,?_,fun h => (huv h).elim⟩
    · intro w
      by_cases hc : ¬ ((G.ends e).1 ∈ ({w} : Shore G) ↔ (G.ends e).2 ∈ ({w} : Shore G))
      · have hw : w = u ∨ w = z := by
          by_contra hn
          push Not at hn
          rcases hends with h | h <;> exact hc (by simp [h,Ne.symm hn.1,Ne.symm hn.2])
        change (G.cut (insert e P) {w}).card ≤ 2
        rw [cut_insert,ite_eq_left hc,card_insert_of_notMem
          (fun h => hne ((mem_cut_iff G _ _ _).mp h).1)]
        change G.degree P w + 1 ≤ 2
        rcases hw with hw | hw
        · rw [hw]
          omega
        · rw [hw]
          omega
      · change (G.cut (insert e P) {w}).card ≤ 2
        rw [cut_insert,ite_eq_right hc]
        exact hdeg w
    · rw [hins,odd_symmDiff G,hpair,hodd]
      ext w
      simp only [mem_symmDiff,mem_insert,mem_singleton]
      by_cases hw : w = u <;> by_cases hz : w = z <;> simp_all

end BoundedWeights.Graph
