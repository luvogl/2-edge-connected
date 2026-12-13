module

public import Solution.Frontier.PivotQuery
public import Solution.Frontier.FrontierRoutes
import Mathlib.Tactic

/-! The pivot field selects the representative ranking of the
comparison proof. All encoded shore sizes use the very same cuts. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierInput.GuessJob
open Graph

variable (x : GuessJob)

private lemma reply_shores {F D : Shore x.a.Expanded} (he : F = D)
    (h : (x.a.detects D).reply.isSome) :
    ((x.a.detects F).reply.elim ∅ (fun s => s.left)) = ((x.a.detects D).reply.get h).left ∧
    ((x.a.detects F).reply.elim ∅ (fun s => s.right)) = ((x.a.detects D).reply.get h).right := by
  subst F
  have hh : ∀ (u : Option (x.a.detects D).Split) (hu : u.isSome),
      u.elim ∅ (fun b => b.left) = (u.get hu).left ∧
        u.elim ∅ (fun b => b.right) = (u.get hu).right := by
    intro u hu
    cases u
    · contradiction
    · exact ⟨rfl,rfl⟩
  exact hh _ h

lemma tested_shores (i : x.Column) (h : x.column i ∈ x.Demands.tested) :
    x.leftSide i = (x.Demands.split (x.column i) h).left ∧
    x.rightSide i = (x.Demands.split (x.column i) h).right :=
  x.reply_shores (x.columnRecord_shore i) (mem_filter.mp h).2.2

lemma rep_shores (i : x.Column) (h : x.isRep i = true) :
    x.leftSide i = (x.Demands.family.split (x.representative i h)).left ∧
    x.rightSide i = (x.Demands.family.split (x.representative i h)).right :=
  x.tested_shores i (x.Demands.tested_of_minimal (x.representative i h))

lemma maxShore_eq (i : x.Column) : x.maxShore i = max (x.leftSide i).card (x.rightSide i).card := by
  unfold maxShore flip
  by_cases h : (x.rightSide i).card < (x.leftSide i).card
  · simp [h,max_eq_left h.le]
  · simp [h,max_eq_right (Nat.le_of_not_gt h)]

lemma right_of_choice (i : x.Column) (h : x.isRep i = true) (b : Bool) :
    (x.Demands.family.choice (x.representative i h) b).right =
      if b then x.leftSide i else x.rightSide i := by
  have hh := x.rep_shores i h
  cases b
  · exact hh.2.symm
  · exact hh.1.symm

lemma pivot_right_max (h : x.isRep x.pivotIndex = true) (r : x.Rep) (b : Bool) :
    (x.Demands.family.choice r b).right.card ≤
      (x.Demands.family.choice (x.representative x.pivotIndex h) (x.flip x.pivotIndex)).right.card := by
  obtain ⟨i,hi,he⟩ := x.index_of_rep r
  have hp := x.pivot_min i
  simp only [pivotScore,h,hi,ite_true] at hp
  have hc : x.maxShore i ≤ x.maxShore x.pivotIndex := by exact_mod_cast (show
    (x.maxShore i : ℚ) ≤ x.maxShore x.pivotIndex by linarith)
  rw [← he,x.right_of_choice i hi b,x.right_of_choice x.pivotIndex h]
  change ((if b then x.leftSide i else x.rightSide i)).card ≤ _
  rw [← show x.maxShore x.pivotIndex = ((if x.flip x.pivotIndex then
    x.leftSide x.pivotIndex else x.rightSide x.pivotIndex)).card by unfold maxShore; split <;> rfl]
  apply le_trans _ hc
  rw [x.maxShore_eq]
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

@[reducible, expose] def modelRanks : RepresentativeRanks x.Demands :=
  if h : x.isRep x.pivotIndex = true then
    x.Demands.rankByPivot (x.representative x.pivotIndex h) (x.flip x.pivotIndex) (x.pivot_right_max h)
  else x.Demands.rankWithoutDemands (fun hn => h (x.pivot_exists_iff.mpr hn))

@[reducible, expose] def frontierRoutes : FrontierRoutes := ⟨x.a,x.guess,x.modelRanks⟩

lemma ranked_pivot (hn : Nonempty x.Rep) :
    ∃ (pivot : x.Rep) (flip : Bool) (hMax : ∀ r b, (x.Demands.family.choice r b).right.card ≤
      (x.Demands.family.choice pivot flip).right.card),
      x.modelRanks = x.Demands.rankByPivot pivot flip hMax := by
  have h := x.pivot_exists_iff.mpr hn
  exact ⟨_,_,x.pivot_right_max h,by simp only [modelRanks,dite_eq_left h]⟩

@[expose] def repRank (i : x.Column) : ℕ :=
  if i = x.pivotIndex then
    if x.flip x.pivotIndex then (x.rightSide i).card else (x.leftSide i).card
  else if x.column x.pivotIndex ⊆ x.leftSide i then (x.leftSide i).card else (x.rightSide i).card

lemma representative_rank (i : x.Column) (h : x.isRep i = true) :
    x.repRank i = x.modelRanks.rank (x.representative i h) := by
  have hp := x.pivot_exists_iff.mpr ⟨x.representative i h⟩
  have hS := x.rep_shores i h
  have he : x.representative i h = x.representative x.pivotIndex hp ↔ i = x.pivotIndex := by
    refine ⟨fun he => familyMember_injective _ (congrArg Subtype.val he),?_⟩
    rintro rfl
    rfl
  rw [modelRanks,dite_eq_left hp]
  change x.repRank i = (x.Demands.family.orient (x.representative x.pivotIndex hp)
    (x.flip x.pivotIndex) (x.representative i h)).left.card
  rw [DemandFamily.orient]
  by_cases hh : i = x.pivotIndex
  · rw [repRank,ite_eq_left hh,ite_eq_left (he.mpr hh),DemandFamily.choice]
    cases hFlip : x.flip x.pivotIndex
    · exact congrArg Finset.card hS.1
    · exact congrArg Finset.card hS.2
  · rw [repRank,ite_eq_right hh,ite_eq_right (fun h => hh (he.mp h))]
    change (if x.column x.pivotIndex ⊆ x.leftSide i then (x.leftSide i).card else (x.rightSide i).card) =
      (if x.column x.pivotIndex ⊆ (x.Demands.family.split (x.representative i h)).left then
        x.Demands.family.split (x.representative i h) else
        (x.Demands.family.split (x.representative i h)).swap).left.card
    rw [hS.1,hS.2]
    split <;> rfl

end WeightedECSS.Frontier.FrontierInput.GuessJob
