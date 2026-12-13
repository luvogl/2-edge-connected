module

public import Solution.Frontier.RestrictedCut
public import Solution.Frontier.SubdivisionEncoding
public import Solution.Frontier.DeficientShoreBounds
import Solution.Machines.Composition
import Mathlib.Tactic

/-! A rational minimum cut detects whether an expanded cluster has a
deficient partition after removing the candidate member. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier
open Graph

structure DeficiencyInput where
  data : SubdivisionInput
  cluster : Shore (subdivided data.G data.J)
  removed : Shore (subdivided data.G data.J)

namespace DeficiencyInput

variable (a : DeficiencyInput)
abbrev Q := subdivided a.data.G a.data.J
abbrev u := subdividedPoint a.data.G a.data.J (realPoint a.data.g)
abbrev Split := DeficientSplit a.Q a.u a.cluster a.removed

@[reducible, expose] def word : Word := frameWord a.data.word (frameWord (setWord a.cluster) (setWord a.removed))

@[expose] def request : Word :=
  frameWord (graphWord a.data.graph) (frameWord (setWord (a.cluster \ a.removed)) (ratWord (1/100)))

private def prep : WordQuery word request :=
  let raw := WordQuery.id word
  let graph := raw.left.pipe (SubdivisionInput.encode.reindex DeficiencyInput.data)
  graph.pair ((raw.right.left.diffMask raw.right.right).pair (WordQuery.const word (ratWord (1/100))))

def detect : Machine := prep.machine.compose MachineRestrictedCut

private lemma price_eq (S T : Shore a.Q) :
    (a.data.graph.price (linksBetween a.data.graph S T) : ℝ) = crossingMass a.Q a.u S T := by
  unfold crossingMass mass price
  change ((∑ e ∈ linksBetween a.Q S T,a.data.guide e : ℚ) : ℝ) = ∑ e ∈ linksBetween a.Q S T,a.u e
  rw [Rat.cast_sum]
  change (∑ i ∈ linksBetween a.Q S T,realPoint a.data.guide i) = _
  simp only [a.data.real_guide,DeficiencyInput.u]

theorem decide_split :
    (detect.runs a.word [false] ∧ ¬ Nonempty a.Split) ∨
    ∃ b : a.Split, detect.runs a.word (true :: setWord b.left) := by
  rcases restricted_cut_threshold a.data.graph (a.cluster \ a.removed) (1/100) with ⟨h,hLo⟩ | ⟨S,hS,hN,hMass,h⟩
  · refine Or.inl ⟨Machine.runs_compose _ _ _ _ _ (prep.runs a) h,?_⟩
    rintro ⟨b⟩
    have hP : b.left ⊂ a.cluster \ a.removed := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨b.left_subset,?_⟩
      obtain ⟨v,hv⟩ := b.right_nonempty
      exact fun he => disjoint_left.mp b.disjoint (he.symm ▸ b.right_subset hv) hv
    have hRight : (a.cluster \ a.removed) \ b.left = b.right := by
      ext v
      rw [← b.covers,mem_sdiff,mem_union]
      have hDis (hl : v ∈ b.left) (hr : v ∈ b.right) := disjoint_left.mp b.disjoint hl hr
      tauto
    have hR := (Rat.cast_le (K := ℝ)).mpr (hLo b.left hP b.left_nonempty)
    rw [hRight,a.price_eq] at hR
    push_cast at hR
    exact hR.not_gt b.thin
  · let T := (a.cluster \ a.removed) \ S
    have hT : T.Nonempty := nonempty_iff_ne_empty.mpr fun h => hS.not_ge (sdiff_eq_empty_iff_subset.mp h)
    have hST : S ∪ T = a.cluster \ a.removed := by rw [union_comm]; exact sdiff_union_of_subset hS.le
    have hR := (Rat.cast_lt (K := ℝ)).mpr hMass
    rw [a.price_eq] at hR
    push_cast at hR
    let W : a.Split := ⟨S,T,hN,hT,disjoint_sdiff,hST,hR⟩
    exact Or.inr ⟨W,Machine.runs_compose _ _ _ _ _ (prep.runs a) h⟩

@[expose] def reply : Option a.Split :=
  if h : ∃ b : a.Split, detect.runs a.word (true :: setWord b.left) then some (Classical.choose h) else none

@[expose] def replyWord : Word := a.reply.elim [false] (fun b => true :: setWord b.left)

def detectQuery : WordQuery word replyWord := ⟨detect,fun a => by
  unfold replyWord reply
  split
  · rename_i h
    exact Classical.choose_spec h
  · rename_i h
    rcases a.decide_split with hNone | hExists
    · exact hNone.1
    · exact (h hExists).elim⟩

theorem reply_available (h : Nonempty a.Split) : ∃ b, a.reply = some b := by
  rcases a.decide_split with hn | he
  · exact (hn.2 h).elim
  · exact ⟨Classical.choose he,by simp [reply,dite_eq_left he]⟩

end DeficiencyInput
end WeightedECSS.Frontier
