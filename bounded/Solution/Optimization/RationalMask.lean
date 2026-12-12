module

public import Solution.Optimization.RationalQueries

/-! Replace the selected entries of a rational vector by a fixed constant. -/

public section
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.WordQuery

variable {A : Type} {input : A → Word} {n : A → ℕ}

private def replacementFields (S : (a : A) → Finset (Fin (n a))) (v : (a : A) → Fin (n a) → ℚ) (a : A) : Word :=
  frameWord (setWord (S a)) (vectorWord (v a))

private def replacementEntry (S : (a : A) → Finset (Fin (n a))) (v : (a : A) → Fin (n a) → ℚ) (q : ℚ) :
    WordQuery (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (replacementFields S v x.1))
      (fun x => ratWord (if x.2 ∈ S x.1 then q else v x.1 x.2)) :=
  let fields := WordQuery.id (fun x : (a : A) × Fin (n a) => frameWord (List.replicate x.2.val true) (replacementFields S v x.1))
  let mask := fields.left.maskBit fields.right.left
  let value := fields.left.ratAt fields.right.right
  (mask.choose (WordQuery.const _ (ratWord q)) value).castOutput fun x => by
    by_cases h : x.2 ∈ S x.1 <;> simp only [h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]

def replaceRatOnMask {S : (a : A) → Finset (Fin (n a))} {v : (a : A) → Fin (n a) → ℚ}
    (width : WordQuery input (fun a => List.replicate (n a) true))
    (mask : WordQuery input (fun a => setWord (S a))) (values : WordQuery input (fun a => vectorWord (v a))) (q : ℚ) :
    WordQuery input (fun a => vectorWord fun e => if e ∈ S a then q else v a e) :=
  (WordQuery.indexed (n := n) (dataWord := replacementFields S v)
    (entry := fun a e => ratWord (if e ∈ S a then q else v a e))
    (width.pair (mask.pair values)) (replacementEntry S v q)).castOutput fun _ => by
    simp only [vectorWord,List.flatMap_def,List.map_ofFn,Function.comp_def]

end BoundedWeights.WordQuery
