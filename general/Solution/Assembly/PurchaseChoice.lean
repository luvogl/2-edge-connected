module

public import Solution.Machines.WordQueries
public import Solution.Optimization.VectorArithmetic
import Solution.Optimization.RationalQueries
import Solution.Machines.WordFolds
import Solution.Machines.Composition
import Solution.Machines.QueryFields
import Mathlib.Tactic

/-! Compare available purchases at the fixed guide and retain the
cheaper one. The fold stores one fixed-width purchase mask. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph

structure Offer (G : Graph) where
  valid : Bool
  bought : Edges G

namespace Offer

variable {G : Graph}

@[reducible, expose] def word (x : Offer G) : Word := frameWord [x.valid] (setWord x.bought)

@[expose] def unavailable : Offer G := ⟨false,∅⟩

@[expose] def prefer (d : Guide G) (x y : Offer G) : Bool :=
  x.valid && (!y.valid || decide (G.cost d x.bought ≤ G.cost d y.bought))

@[expose] def better (d : Guide G) (x y : Offer G) : Offer G := if prefer d x y then x else y

lemma dominates_left (d : Guide G) (x y : Offer G) (h : x.valid = true) :
    (better d x y).valid = true ∧ G.cost d (better d x y).bought ≤ G.cost d x.bought := by
  by_cases hn : y.valid = true
  · by_cases hLe : G.cost d x.bought ≤ G.cost d y.bought
    · simp [better,prefer,h,hn,hLe]
    · simp [better,prefer,h,hn,hLe,le_of_not_ge hLe]
  · have hn' := Bool.eq_false_of_not_eq_true hn
    simp [better,prefer,h,hn']

lemma dominates_right (d : Guide G) (x y : Offer G) (h : y.valid = true) :
    (better d x y).valid = true ∧ G.cost d (better d x y).bought ≤ G.cost d y.bought := by
  by_cases hX : x.valid = true
  · by_cases hLe : G.cost d x.bought ≤ G.cost d y.bought <;> simp [better,prefer,h,hX,hLe]
  · have hX' := Bool.eq_false_of_not_eq_true hX
    simp [better,prefer,h,hX']

lemma better_eq (d : Guide G) (x y : Offer G) : better d x y = x ∨ better d x y = y := by
  unfold better
  split <;> simp

structure Choice where
  G : Graph
  d : Guide G
  first : Offer G
  second : Offer G

@[reducible, expose] def Choice.context (c : Choice) : Word :=
  frameWord c.first.word (frameWord (vectorWord c.d) c.second.word)

def choose : WordQuery Choice.context (fun c => (better c.d c.first c.second).word) :=
  let raw := WordQuery.id Choice.context
  let price : WordQuery Choice.context (fun c => vectorWord c.d) := raw.right.left
  let price₁ : WordQuery Choice.context (fun c => ratWord (c.G.cost c.d c.first.bought)) :=
    raw.left.right.sumOn price
  let price₂ : WordQuery Choice.context (fun c => ratWord (c.G.cost c.d c.second.bought)) :=
    raw.right.right.right.sumOn price
  let leq := (price₂.lessRat price₁).notBit
  let test := raw.left.left.andBit (raw.right.right.left.notBit.orBit leq)
  (test.choose raw.left raw.right.right).castOutput fun c => by
    have h : (!decide (c.G.cost c.d c.second.bought < c.G.cost c.d c.first.bought)) =
        decide (c.G.cost c.d c.first.bought ≤ c.G.cost c.d c.second.bought) := by
      by_cases h : c.G.cost c.d c.first.bought ≤ c.G.cost c.d c.second.bought
      · simp [h,not_lt_of_ge h]
      · simp [h,lt_of_not_ge h]
    rw [h]
    unfold better prefer
    split <;> rfl

@[reducible, expose] def memory (d : Guide G) (offer : Offer G) : Word := frameWord (vectorWord d) offer.word

private abbrev Step := (G : Graph) × Guide G × Offer G × Offer G

@[reducible] private def stepWord (r : Step) : Word :=
  frameWord (memory r.2.1 r.2.2.1) r.2.2.2.word

private def step : WordQuery stepWord (fun r => memory r.2.1 (better r.2.1 r.2.2.2 r.2.2.1)) :=
  let raw := WordQuery.id stepWord
  let args : WordQuery stepWord (fun r => (⟨r.1,r.2.1,r.2.2.2,r.2.2.1⟩ : Choice).context) := raw.right.pair raw.left
  raw.left.left.pair (args.pipe (choose.reindex (fun r : Step => ⟨r.1,r.2.1,r.2.2.2,r.2.2.1⟩)))

@[expose] def fold (d : Guide G) (init : Offer G) (l : List (Offer G)) : Offer G :=
  l.foldl (fun saved curr => better d curr saved) init

lemma fold_dominates_initial (d : Guide G) (init : Offer G) (l : List (Offer G)) (h : init.valid = true) :
    (fold d init l).valid = true ∧ G.cost d (fold d init l).bought ≤ G.cost d init.bought := by
  induction l generalizing init with
  | nil => exact ⟨h,le_rfl⟩
  | cons x l ih =>
    have hStep := dominates_right d x init h
    obtain ⟨hF,hCost⟩ := ih (better d x init) hStep.1
    exact ⟨hF,hCost.trans hStep.2⟩

lemma fold_dominates (d : Guide G) (init : Offer G) {l : List (Offer G)} {x : Offer G}
    (hx : x ∈ l) (h : x.valid = true) :
    (fold d init l).valid = true ∧ G.cost d (fold d init l).bought ≤ G.cost d x.bought := by
  induction l generalizing init with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · have hStep := dominates_left d x init h
      obtain ⟨hF,hCost⟩ := fold_dominates_initial d (better d x init) rs hStep.1
      exact ⟨hF,hCost.trans hStep.2⟩
    · exact ih (better d r init) hm

lemma fold_origin (d : Guide G) (l : List (Offer G)) (init : Offer G) :
    fold d init l = init ∨ fold d init l ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rcases ih (better d x init) with h | h
    · change fold d init (x::l) = better d x init at h
      rcases better_eq d x init with he | he
      · exact Or.inr (by rw [h,he]; exact List.mem_cons_self)
      · exact Or.inl (h.trans he)
    · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma memory_length (d : Guide G) (a b : Offer G) : (memory d a).length = (memory d b).length := by
  simp only [memory,frameWord_length,word,List.length_cons,List.length_nil,setWord,List.length_ofFn]

private theorem fold_trace (d : Guide G) (l : List (Offer G)) (init : Offer G) :
    WidthPreservingWordFold step.machine (memory d init) (l.map word) (memory d (fold d init l)) := by
  induction l generalizing init with
  | nil => exact .nil _
  | cons x l ih =>
    exact .cons (step.runs ⟨G,d,init,x⟩) (memory_length d _ _) (ih (better d x init))

def foldMachine : Machine := Machine.foldWords step.machine

theorem runs_foldMachine (d : Guide G) (l : List (Offer G)) (init : Offer G) :
    foldMachine.runs (frameWord (memory d init) (wordBatch (l.map word))) (memory d (fold d init l)) :=
  Machine.runs_foldWords _ _ _ _ (fold_trace d l init)

end Offer
end WeightedECSS.Assembly
