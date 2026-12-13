module

public import Solution.Frontier.PartitionCuts
public import Solution.Graph.RootedTreeEdges
import Solution.Graph.DegreeEncoding
import Solution.Graph.QueryOperations
import Solution.Machines.FrameFields
import Solution.Machines.IndexedChoice
import Solution.Machines.SelectionQueries
import Mathlib.Tactic

/-! Root the augmentation at a tree leaf. Removing that vertex leaves the
base tree connected on the remaining vertices. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

variable {G : Graph} {A : Edges G}

lemma tree_leaf_exists (hA : G.tree A) (hn : 2 ≤ G.n) : ∃ v, G.degree A v = 1 := by
  let r : V G := ⟨0,by omega⟩
  obtain ⟨v,_,hMax⟩ := exists_max_image (univ : Shore G) (G.rootDepth A r) ⟨r,mem_univ _⟩
  have he (f : E G) (hf : f ∈ G.cut A {v}) : (G.rootEnds A r f).2 = v := by
    have h := (G.mem_cut_iff A {v} f).mp hf
    have hI : G.incident v f := by
      change (G.ends f).1 = v ∨ (G.ends f).2 = v
      simp only [mem_singleton] at h
      tauto
    rcases (G.rootEnds_incident A r f v).mp hI with hp | hc
    · have hD := (G.rootEnds_order hA r h.1).2.2.1
      rw [hp] at hD
      have hh := hMax (G.rootEnds A r f).2 (mem_univ _)
      omega
    · exact hc
  have hOne : (G.cut A {v}).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    exact G.rootEnds_child_unique hA r ((G.mem_cut_iff _ _ _).mp hf).1 ((G.mem_cut_iff _ _ _).mp hg).1
      ((he f hf).trans (he g hg).symm)
  let w : V G := if (v.val = 0) then ⟨1,by omega⟩ else r
  have hne : w ≠ v := by
    by_cases h : v.val = 0
    · intro he
      have hh := congrArg (fun x : V G => x.val) he
      simp [w,h] at hh
    · exact fun he => h (by simpa [w,h,r] using (congrArg (fun x : V G => x.val) he).symm)
  have hNon := (hA.2 v w) {v} ⟨mem_singleton_self _,fun h => hne (mem_singleton.mp h)⟩
  exact ⟨v,le_antisymm hOne (card_pos.mpr hNon)⟩

lemma leaf_delete_connected (hA : G.tree A) {r : V G} (hr : G.degree A r = 1) (S : Shore G)
    (hS : S.Nonempty) (hrS : r ∉ S) (hOut : ∃ w : V G, w ≠ r ∧ w ∉ S) :
    (deleteCut G A r S).Nonempty := by
  obtain ⟨e,he⟩ := card_eq_one.mp hr
  have hEdge : e ∈ G.cut A {r} := he.symm ▸ mem_singleton_self e
  obtain ⟨heA,hj⟩ := (G.mem_cut_iff A {r} e).mp hEdge
  let w : V G := if (G.ends e).1 = r then (G.ends e).2 else (G.ends e).1
  let U := if w ∈ S then insert r S else S
  have hSame (v : V G) (hv : v ≠ r) : v ∈ U ↔ v ∈ S := by
    by_cases h : w ∈ S <;> simp [U,h,hv]
  obtain ⟨v,hv⟩ := hS
  obtain ⟨z,hzr,hz⟩ := hOut
  have hUr : G.separates U v z := ⟨(hSame v (fun h => hrS (h ▸ hv))).mpr hv,fun h => hz ((hSame z hzr).mp h)⟩
  obtain ⟨f,hf⟩ := hA.2 v z U hUr
  obtain ⟨hfA,hCut⟩ := (G.mem_cut_iff A U f).mp hf
  have heStay : ((G.ends e).1 ∈ U ↔ (G.ends e).2 ∈ U) := by
    simp only [mem_singleton] at hj
    by_cases hL : (G.ends e).1 = r
    · have hR : (G.ends e).2 ≠ r := fun h => hj (iff_of_true hL h)
      by_cases hW : (G.ends e).2 ∈ S <;> simp [w,U,hL,hR,hrS,hW]
    · have hR : (G.ends e).2 = r := by tauto
      by_cases hW : (G.ends e).1 ∈ S <;> simp [w,U,hL,hR,hrS,hW]
  have hfe : f ≠ e := fun h => hCut (h.symm ▸ heStay)
  have hAvoid : (G.ends f).1 ≠ r ∧ (G.ends f).2 ≠ r := by
    have hI : f ∉ G.cut A {r} := fun h => hfe (mem_singleton.mp (he ▸ h))
    have hp : (G.ends f).1 ∈ ({r} : Shore G) ↔ (G.ends f).2 ∈ ({r} : Shore G) :=
      not_not.mp fun h => hI ((G.mem_cut_iff A {r} f).mpr ⟨hfA,h⟩)
    simp only [mem_singleton] at hp
    by_contra h
    have h' : (G.ends f).1 = r ∨ (G.ends f).2 = r := by tauto
    have hl := h'.elim id hp.mpr
    have hh := hp.mp hl
    exact hCut (by simp only [hl,hh])
  exact ⟨f,mem_deleteCut_iff.mpr ⟨hfA,hAvoid.1,hAvoid.2,fun h =>
    hCut ((hSame _ hAvoid.1).trans (h.trans (hSame _ hAvoid.2).symm))⟩⟩

private structure LeafData where
  G : Graph
  A : Edges G

private def LeafData.word (a : LeafData) : Word := frameWord (graphWord a.G) (setWord a.A)
private abbrev LeafSlot := (a : LeafData) × V a.G
private def leafSlot (s : LeafSlot) : Word := frameWord (List.replicate s.2.val true) s.1.word

private def leafPred (a : LeafData) (v : V a.G) : Bool := decide (a.G.degree a.A v = 1)

private def leafBit : WordQuery leafSlot (fun s => [leafPred s.1 s.2]) :=
  let raw := WordQuery.id leafSlot
  let degree : WordQuery leafSlot (fun s => natWord (s.1.G.degree s.1.A s.2)) :=
    raw.mapOutput Machine.degreeOnMask fun s => Machine.runs_degreeOnMask s.1.G s.1.A s.2
  degree.eqNat (WordQuery.const leafSlot (natWord 1))

private def leafQuery : WordQuery LeafData.word (fun a =>
    ((List.finRange a.G.n).find? (leafPred a)).elim [] (fun v => List.replicate v.val true)) :=
  let raw := WordQuery.id LeafData.word
  let basis := (raw.left.vertexTicks (G := LeafData.G)).pair raw
  basis.firstOr (p := leafPred) (v := fun _ v => List.replicate v.val true)
    leafBit (WordQuery.id leafSlot).left (WordQuery.const LeafData.word [])

def MachineLeaf : Machine := leafQuery.machine

theorem runs_leaf (hA : G.tree A) (hn : 2 ≤ G.n) : ∃ r : V G,
    MachineLeaf.runs (frameWord (graphWord G) (setWord A)) (List.replicate r.val true) ∧ G.degree A r = 1 := by
  let a : LeafData := ⟨G,A⟩
  have h := leafQuery.runs a
  rcases hFind : (List.finRange G.n).find? (fun v => decide (G.degree A v = 1)) with _ | r
  · obtain ⟨v,hv⟩ := tree_leaf_exists hA hn
    exact (List.find?_eq_none.mp hFind v (List.mem_finRange v) (decide_eq_true hv)).elim
  · change leafQuery.machine.runs a.word
      (((List.finRange G.n).find? fun v => decide (G.degree A v = 1)).elim [] (fun v => List.replicate v.val true)) at h
    rw [hFind] at h
    exact ⟨r,h,of_decide_eq_true (List.find?_some (p := fun v => decide (G.degree A v = 1)) hFind)⟩

end WeightedECSS.Frontier
