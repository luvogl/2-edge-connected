module

public import Solution.Terminal.ReplayUnique
public import Solution.Ascending.BandTables
import Solution.Graph.ComponentEdges
import Solution.Graph.CutSums
import Mathlib.Tactic

/-! Read the penalty action at a band using the endpoints of its sole purchased crossing. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph.Climb

variable {G : Graph} (a : Climb G)

@[expose] def crossingEnd (S : Shore G) (f : E G) (outside : Bool) : V G :=
  if (G.ends f).1 ∈ S then
    if outside then (G.ends f).2 else (G.ends f).1
  else if outside then (G.ends f).1 else (G.ends f).2

@[expose] def crossingParent (j : ℕ) (f : E G) : Shore G := a.partAt (j+1) (G.ends f).1

@[expose] def splitChild (j : ℕ) (f : E G) : Shore G := a.partAt j (G.ends f).1

@[expose] def freshReplay (t : Trace G) (j : ℕ) (S : Shore G) (f : E G) : Penalty G :=
  let C := a.crossingParent j f
  let v := a.splitChild j f
  let D := a.fresh t j C S
  let L := a.longLabels j C (t.connectors j C) D
  if G.cut (t.entry j) S = ∅ then
    ⟨L.sort,if D = L then [] else [a.partAt j (crossingEnd S f false),a.partAt j (crossingEnd S f true)]⟩
  else ⟨(G.away L v).sort,[v]⟩

@[expose] def stepReplay (t : Trace G) (j : ℕ) (S : Shore G) (f : E G) (P : Penalty G) : Penalty G :=
  let C := a.crossingParent j f
  let v := a.splitChild j f
  let D := a.fresh t j C S
  if a.large j C ∧ D.Nonempty then a.freshReplay t j S f
  else if G.cut (t.entry j) S = ∅ then ⟨[],[]⟩
  else if a.large j C ∧ a.eligibleChild j v then ⟨[],[v]⟩
  else ⟨P.coords ++ D.sort,P.cuts⟩

theorem partAt_eq {j : ℕ} {S : Shore G} {v : V G} (hS : S ∈ a.parts j) (hv : v ∈ S) : a.partAt j v = S :=
  G.component_eq_of_mem hS hv

theorem partAt_mem (j : ℕ) (v : V G) : a.partAt j v ∈ a.parts j := (G.mem_components_iff _ _).mpr ⟨v,rfl⟩

theorem crossingBankParts {j : ℕ} {S v w : Shore G} {f : E G}
    (hv : v ∈ a.parts j) (hw : w ∈ a.parts j) (hf : f ∈ G.cut univ S) (hV : v ⊆ S) (hW : Disjoint w S)
    (hb : f ∈ G.betweenParts v w) :
    a.partAt j (crossingEnd S f false) = v ∧ a.partAt j (crossingEnd S f true) = w := by
  have hCross := ((G.mem_cut_iff _ _ _).mp hf).2
  have hBv := ((G.mem_cut_iff _ _ _).mp (mem_inter.mp hb).1).2
  have hBw := ((G.mem_cut_iff _ _ _).mp (mem_inter.mp hb).2).2
  have hd : ∀ {u}, u ∈ w → u ∉ S := fun h k => disjoint_left.mp hW h k
  by_cases h : (G.ends f).1 ∈ S
  · have hnot : (G.ends f).2 ∉ S := fun hn => hCross (iff_of_true h hn)
    have hV' : (G.ends f).1 ∈ v := by by_contra hn; exact hBv (iff_of_false hn (fun hv => hnot (hV hv)))
    have hW' : (G.ends f).2 ∈ w := by by_contra hn; exact hBw (iff_of_false (fun hw => hd hw h) hn)
    simp only [crossingEnd,h,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨a.partAt_eq hv hV',a.partAt_eq hw hW'⟩
  · have hyes : (G.ends f).2 ∈ S := by by_contra hn; exact hCross (iff_of_false h hn)
    have hV' : (G.ends f).2 ∈ v := by by_contra hn; exact hBv (iff_of_false (fun hv => h (hV hv)) hn)
    have hW' : (G.ends f).1 ∈ w := by by_contra hn; exact hBw (iff_of_false hn (fun hw => hd hw hyes))
    simp only [crossingEnd,h,ite_false,Bool.false_eq_true,ite_true]
    exact ⟨a.partAt_eq hv hV',a.partAt_eq hw hW'⟩

theorem freshReplay_eq {t : Trace G} {j : ℕ} {S C : Shore G} {f : E G} {P : Penalty G}
    (hAB : t.entry j ⊆ t.bought (j+1)) (hcut : G.cut (t.bought (j+1)) S = {f})
    (hC : C = a.crossingParent j f) (hP : a.freshPenalty t j C S P) : a.freshReplay t j S f = P := by
  subst C
  unfold freshPenalty at hP
  dsimp only at hP
  by_cases hA : G.cut (t.entry j) S = ∅
  · rw [ite_eq_left hA] at hP
    unfold freshReplay
    dsimp only
    rw [ite_eq_left hA]
    split at hP
    · rename_i hD
      rw [ite_eq_left hD]
      exact hP.symm
    · rename_i hD
      rw [ite_eq_right hD]
      obtain ⟨v,hv,w,hw,hvS,hwS,_,_,_,hBetween,rfl⟩ := hP
      have hf : f ∈ G.cut (t.bought (j+1)) S := hcut ▸ mem_singleton_self f
      obtain ⟨h₁,h₂⟩ := a.crossingBankParts (mem_filter.mp hv).1 (mem_filter.mp hw).1
        (G.cut_mono (subset_univ _) _ hf) hvS hwS (hBetween (mem_union_left _ hf))
      rw [h₁,h₂]
  · rw [ite_eq_right hA] at hP
    obtain ⟨v,hv,_,hVC,_,_,_,_,rfl⟩ := hP
    have hOld := prior_sole_crossing hAB hcut hA
    have hEq : a.splitChild j f = v := a.partAt_eq (mem_filter.mp hv).1
      (mem_filter.mp (sole_crossing_in_part hOld hVC)).2.1
    simp only [freshReplay,hA,ite_false,hEq]

theorem stepReplay_eq {t : Trace G} {j : ℕ} {S : Shore G} {f : E G} {P Q : Penalty G} {prior : Penalty G → Prop}
    (hAB : t.entry j ⊆ t.bought (j+1)) (hf : G.cut (t.bought (j+1)) S = {f})
    (hPrev : G.cut (t.entry j) S = {f} → ∀ P', prior P' → Q = P')
    (hP : a.stepPenalty t j S prior P) : a.stepReplay t j S f Q = P := by
  obtain ⟨C,hC,hCC,hP⟩ := hP
  have hEq : a.crossingParent j f = C := a.partAt_eq hC (mem_filter.mp (sole_crossing_in_part hf hCC)).2.1
  unfold stepReplay
  dsimp only at hP ⊢
  rw [hEq]
  by_cases hF : a.large j C ∧ (a.fresh t j C S).Nonempty
  · rw [ite_eq_left hF] at hP ⊢
    exact a.freshReplay_eq hAB hf hEq.symm hP
  · rw [ite_eq_right hF] at hP ⊢
    by_cases hA : G.cut (t.entry j) S = ∅
    · rw [ite_eq_left hA] at hP ⊢
      exact hP.2.symm
    · rw [ite_eq_right hA] at hP ⊢
      obtain ⟨v,hv,hs,hP⟩ := hP
      have hOld := prior_sole_crossing hAB hf hA
      have hV : a.splitChild j f = v := a.partAt_eq (mem_filter.mp hv).1 (mem_filter.mp (sole_crossing_in_part hOld hs)).2.1
      rw [hV]
      by_cases hE : a.large j C ∧ a.eligibleChild j v
      · rw [ite_eq_left hE] at hP ⊢
        simpa [Graph.away] using hP.2.2.2.symm
      · rw [ite_eq_right hE] at hP ⊢
        obtain ⟨P',hCurrent,rfl⟩ := hP
        rw [hPrev hOld P' hCurrent]

end WeightedECSS.Graph.Climb
