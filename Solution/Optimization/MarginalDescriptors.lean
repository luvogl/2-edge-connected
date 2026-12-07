module

public import Solution.Machines.QueryFields

/-! Write the coefficients of the node-total and edge-marginal equations. -/

public section
noncomputable section
set_option autoImplicit false

namespace BoundedWeights

structure MarginalColumn where
  paired : Bool
  owner : ℕ
  first : ℕ
  second : ℕ

structure MarginalEquation where
  total : Bool
  right : Bool
  vertex : ℕ
  edge : ℕ
  state : ℕ

@[expose] def MarginalColumn.word (c : MarginalColumn) : Word :=
  frameWord [c.paired] (frameWord (natWord c.owner) (frameWord (natWord c.first) (natWord c.second)))

@[expose] def MarginalEquation.word (e : MarginalEquation) : Word :=
  frameWord [e.total] (frameWord [e.right] (frameWord (natWord e.vertex)
    (frameWord (natWord e.edge) (natWord e.state))))

@[expose] def MarginalEquation.positive (e : MarginalEquation) (c : MarginalColumn) : Bool :=
  (e.total && !c.paired && decide (c.owner = e.vertex)) ||
    (!e.total && c.paired && decide (c.owner = e.edge) && decide ((if e.right then c.second else c.first) = e.state))

@[expose] def MarginalEquation.negative (e : MarginalEquation) (c : MarginalColumn) : Bool :=
  !e.total && !c.paired && decide (c.owner = e.vertex) && decide (c.first = e.state)

@[expose] def MarginalEquation.coef (e : MarginalEquation) (c : MarginalColumn) : ℚ :=
  if e.positive c then 1 else if e.negative c then -1 else 0

@[expose] def MarginalEquation.rhs (e : MarginalEquation) : ℚ := if e.total then 1 else 0

private def coefficientInput (x : MarginalEquation × MarginalColumn) : Word := frameWord x.2.word x.1.word

private def coefficientQuery (reverse : Bool) : WordQuery coefficientInput
    (fun x => ratWord (if reverse then -x.1.coef x.2 else x.1.coef x.2)) :=
  let args := WordQuery.id coefficientInput
  let col := args.left
  let row := args.right
  let paired := col.left
  let cOwner := col.right.left
  let cFirst := col.right.right.left
  let cSecond := col.right.right.right
  let total := row.left
  let right := row.right.left
  let v := row.right.right.left
  let e := row.right.right.right.left
  let s := row.right.right.right.right
  let cState : WordQuery coefficientInput (fun x => natWord (if x.1.right then x.2.second else x.2.first)) :=
    (right.choose cSecond cFirst).castOutput (fun x => by cases x.1.right <;> rfl)
  let pos := ((total.andBit paired.notBit).andBit (cOwner.eqNat v)).orBit
    ((((total.notBit.andBit paired).andBit (cOwner.eqNat e))).andBit (cState.eqNat s))
  let neg := (((total.notBit.andBit paired.notBit).andBit (cOwner.eqNat v))).andBit (cFirst.eqNat s)
  let plus := WordQuery.const coefficientInput (ratWord (if reverse then -1 else 1))
  let minus := WordQuery.const coefficientInput (ratWord (if reverse then 1 else -1))
  let zero := WordQuery.const coefficientInput (ratWord 0)
  (pos.choose plus (neg.choose minus zero)).castOutput fun x => by
    change (if x.1.positive x.2 then ratWord (if reverse then -1 else 1)
      else if x.1.negative x.2 then ratWord (if reverse then 1 else -1) else ratWord 0) = _
    cases reverse <;> cases hp : x.1.positive x.2 <;> cases hn : x.1.negative x.2 <;>
      simp [MarginalEquation.coef,hp,hn]

noncomputable def Machine.marginalCoefficient (reverse : Bool) : Machine := (coefficientQuery reverse).machine

theorem Machine.runs_marginalCoefficient (reverse : Bool) (e : MarginalEquation) (c : MarginalColumn) :
    (Machine.marginalCoefficient reverse).runs (frameWord c.word e.word)
      (ratWord (if reverse then -e.coef c else e.coef c)) :=
  (coefficientQuery reverse).runs (e,c)

private def rhsQuery (reverse : Bool) :
    WordQuery MarginalEquation.word (fun e => ratWord (if reverse then -e.rhs else e.rhs)) :=
  let total := (WordQuery.id MarginalEquation.word).left
  (total.choose (WordQuery.const MarginalEquation.word (ratWord (if reverse then -1 else 1)))
    (WordQuery.const MarginalEquation.word (ratWord 0))).castOutput (fun x => by
      cases reverse <;> cases h : x.total <;> simp [MarginalEquation.rhs,h])

noncomputable def Machine.marginalRhs (reverse : Bool) : Machine := (rhsQuery reverse).machine

theorem Machine.runs_marginalRhs (reverse : Bool) (e : MarginalEquation) :
    (Machine.marginalRhs reverse).runs e.word (ratWord (if reverse then -e.rhs else e.rhs)) :=
  (rhsQuery reverse).runs e

end BoundedWeights
