module

public import Solution.Ascending.BridgeLeaves
public import Solution.Ascending.LeavesAndSplitting
import Solution.Ascending.BankOrientation
import Solution.Ascending.SmallFresh
import Solution.Graph.ComponentEdges
import Mathlib.Tactic

/-! If a large merger has no fresh crossing, the exterior incidence of
its eligible leaves witnesses that both shifted shores are proper. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

theorem eligible_shift_shores {t : Trace G} {i : ℕ} (ha : a.valid) (hi : i < a.p.count)
    (hres : t.residue < periodB) (hp : a.prefixOK i (t.entry i))
    (hinv : a.invariant i (t.entry i) (Climb.age t i) (t.flags i) (a.entryPenalty t i))
    (hs : a.bandStep t i)
    {C S v : Shore G} (hc : a.large i C) (hv : v ∈ a.kids i C) (he : a.eligibleChild i v)
    {f : E G} (hcut : G.cut (t.bought (i+1)) S = {f})
    (hex : f ∈ G.exposedBridges a.x (t.bought (i+1)) (a.reserve (i+1) (t.bought (i+1))))
    (hf : f ∈ G.internal (t.entry i) v) (hF : a.fresh t i C S = ∅) :
    G.proper (S \ v) ∧ G.proper (S ∪ v) := by
  let A := t.entry i
  let X := a.external i C
  have hcount : 2 ≤ (a.kids i C).card := (by decide : 2 ≤ 3).trans (a.large_kids_card hc)
  have hA := G.cut_of_subset_of_singleton hs.1 hcut (mem_filter.mp hf).1
  obtain ⟨g,hg,hgeq⟩ := a.bandStep_old_exposed ha hp hs ⟨f,hex,hcut⟩ (hA.symm ▸ singleton_nonempty f)
  have hgf : g = f := by simpa only [singleton_inj] using hgeq.symm.trans hA
  have hInv : a.invariant i A (Climb.age t i) (t.flags i) := by
    intro C hC S hS hcross
    obtain ⟨P,_,hP⟩ := hinv C hC S hS hcross
    exact ⟨P,trivial,hP⟩
  have hleaves := (leaves_and_splitting G a ha i hi A hp (Climb.age t i)
    (age_le_period hres i) (t.flags i) hInv).2 C hc.1 hcount |>.2 v hv he |>.2
  have hX : G.cut X S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e heX
    obtain ⟨heX,hsep⟩ := (G.mem_cut_iff _ _ _).mp heX
    by_cases hB : e ∈ t.bought (i+1)
    · have heq : e = f := mem_singleton.mp (hcut ▸ (G.mem_cut_iff _ _ _).mpr ⟨hB,hsep⟩)
      exact a.external_crosses_old hp heX (G.joined_of_mem (heq.symm ▸ (mem_filter.mp hf).1))
    · exact notMem_empty e (hF ▸ (G.mem_cut_iff _ _ _).mpr ⟨mem_sdiff.mpr ⟨heX,hB⟩,hsep⟩)
  have extWitness {B : Shore G} (hB : B ∈ a.leaves i A v) :
      ∃ u ∈ B, ∃ w ∉ v, u ∈ S ↔ w ∈ S := by
    obtain ⟨hb₁,hb₂⟩ := hleaves B hB
    obtain ⟨e,he'⟩ : (G.cut X B).Nonempty := by
      by_contra! hzero
      change _ ≤ G.mass a.x (G.cut X B) at hb₂
      rw [hzero] at hb₂
      simp only [mass,sum_empty] at hb₂
      linarith only [hb₁,hb₂]
    obtain ⟨heX,hcross⟩ := (G.mem_cut_iff _ _ _).mp he'
    have heS : (G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S :=
      (G.cut_eq_empty_iff _ _).mp hX e heX
    have hbV := (mem_filter.mp (mem_filter.mp hB).1).2
    have hvA : v ∈ G.components A := hp.2.2.symm ▸ (mem_filter.mp hv).1
    have hNo (h₁ : (G.ends e).1 ∈ v) (h₂ : (G.ends e).2 ∈ v) : False :=
      a.external_crosses_old hp heX (G.joined_mono (fun _ he => (G.mem_componentEdges.mp he).1)
        (G.joined_componentEdges_of_mem hvA h₁ h₂))
    by_cases hL : (G.ends e).1 ∈ B
    · exact ⟨_,hL,_,hNo (hbV hL),heS⟩
    · have hR : (G.ends e).2 ∈ B := by by_contra hn; exact hcross (iff_of_false hL hn)
      exact ⟨_,hR,_,fun hn => hNo hn (hbV hR),heS.symm⟩
  obtain ⟨⟨B,hB,hBS⟩,⟨D,hD,hDS⟩⟩ :=
    a.exposed_sides_have_leaves hp (mem_filter.mp hv).1 (hgf ▸ hg) hf hA
  obtain ⟨u,hu,w,hw,hwS⟩ := extWitness hB
  obtain ⟨u',hu',w',hw',hw'S⟩ := extWitness hD
  have hgood : w ∈ S \ v := mem_sdiff.mpr ⟨hwS.mp (hBS hu),hw⟩
  have hbad : w' ∉ S ∪ v := fun hmem =>
    (mem_union.mp hmem).elim (fun h => disjoint_left.mp hDS hu' (hw'S.mpr h)) hw'
  exact ⟨⟨⟨w,hgood⟩,fun h => hbad (mem_union_left _ (mem_sdiff.mp
    (h.symm ▸ mem_univ w' : w' ∈ S \ v)).1)⟩,
    ⟨⟨w,mem_union_left _ (mem_sdiff.mp hgood).1⟩,fun h => hbad (h.symm ▸ mem_univ _)⟩⟩

end WeightedECSS.Graph.Climb
