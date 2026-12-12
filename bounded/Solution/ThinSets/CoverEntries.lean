module

public import Solution.ThinSets.CoverMatrixRecords
import Solution.Machines.FiniteLookup

/-! Serialize one enabled coordinate or one marginal equation at a time. -/

public section
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

namespace BoundedWeights.ThinInput

@[expose] def columnRecord (c : MarginalColumn) (enabled : Bool) (cost : ℚ) : Word :=
  frameWord c.word (frameWord [enabled] (ratWord cost))

@[expose] def nodeColumn (a : ThinInput) (b : ℕ) (q : ℚ) (v : V a.G) (i : Fin (a.stateCount b)) : Word :=
  let s := a.stateOrder b i
  columnRecord ⟨false,v.val,i.val,0⟩ (decide (a.G.stateAllowed a.T a.r a.U v s))
    (a.G.coverCost a.reference q (.inl (v,s)))

@[expose] def edgeColumn (a : ThinInput) (b : ℕ) (e : E a.G) (i j : Fin (a.stateCount b)) : Word :=
  columnRecord ⟨true,e.val,i.val,j.val⟩
    (decide (a.G.stateCompatible a.T a.r a.U e (a.stateOrder b i) (a.stateOrder b j))) 0

abbrev NodeEntry (b : ℕ) := (a : ThinInput) × ((V a.G × Fin (a.stateCount b)) × ℚ)

@[expose] def nodeEntryWord {b : ℕ} (x : NodeEntry b) : Word :=
  frameWord (x.1.stateRecord b x.2.1.2) (frameWord (x.1.vertexRecord x.2.1.1) (ratWord x.2.2))

def nodeColumnQuery (b : ℕ) : WordQuery (nodeEntryWord (b := b)) (fun x => x.1.nodeColumn b x.2.2 x.2.1.1 x.2.1.2) :=
  let fields := WordQuery.id (nodeEntryWord (b := b))
  let id := fields.left.left
  let bag := fields.left.right
  let vert := fields.right.left
  let q := fields.right.right
  let label := (WordQuery.const _ [false]).pair (vert.left.pair (id.pair (WordQuery.const _ (natWord 0))))
  let flags := (bag.pair (vert.right.left.pair vert.right.right.left)).pipe
    (allowedState.reindex (fun x : NodeEntry b => ⟨⟨x.1,x.2.1.1⟩,x.1.stateOrder b x.2.1.2⟩))
  let cost := (q.pair (bag.pair vert.right.right.right)).pipe
    (writeBagCost.reindex (fun x : NodeEntry b => (⟨⟨x.1,x.2.1.1⟩,x.1.stateOrder b x.2.1.2⟩,x.2.2)))
  label.pair (flags.pair cost)

abbrev EdgeEntry (b : ℕ) := (a : ThinInput) × E a.G × (Fin (a.stateCount b) × Fin (a.stateCount b))

@[expose] def edgeEntryWord {b : ℕ} (x : EdgeEntry b) : Word :=
  frameWord (frameWord (x.1.stateRecord b x.2.2.1) (x.1.stateRecord b x.2.2.2)) (x.1.edgeRecord x.2.1)

def edgeColumnQuery (b : ℕ) : WordQuery (edgeEntryWord (b := b))
    (fun x => x.1.edgeColumn b x.2.1 x.2.2.1 x.2.2.2) :=
  let fields := WordQuery.id (edgeEntryWord (b := b))
  let left := fields.left.left
  let right := fields.left.right
  let edge := fields.right
  let label := (WordQuery.const _ [true]).pair (edge.left.pair (left.left.pair right.left))
  let flags := (left.right.pair (right.right.pair edge.right.right.right)).pipe
    (compatibleStates.reindex (fun x : EdgeEntry b => ⟨⟨x.1,x.2.1⟩,x.1.stateOrder b x.2.2.1,x.1.stateOrder b x.2.2.2⟩))
  label.pair (flags.pair (WordQuery.const _ (ratWord 0)))

@[expose] def totalEquation (v : ℕ) : MarginalEquation := ⟨true,false,v,0,0⟩

@[expose] def sidedEquation (side : Bool) (a : ThinInput) (b : ℕ) (e : E a.G) (i : Fin (a.stateCount b)) :
    MarginalEquation :=
  let endpoints := a.G.rootEnds a.T a.r e
  ⟨false,side,(if side then endpoints.2 else endpoints.1).val,e.val,i.val⟩

def totalEquationQuery : WordQuery (fun x : CoverVertex => x.1.vertexRecord x.2)
    (fun x => (totalEquation x.2.val).word) :=
  let v := (WordQuery.id (fun x : CoverVertex => x.1.vertexRecord x.2)).left
  (WordQuery.const _ [true]).pair ((WordQuery.const _ [false]).pair
    (v.pair ((WordQuery.const _ (natWord 0)).pair (WordQuery.const _ (natWord 0)))))

abbrev EdgeState (b : ℕ) := (a : ThinInput) × E a.G × Fin (a.stateCount b)

def sidedEquationQuery (side : Bool) (b : ℕ) :
    WordQuery (fun x : EdgeState b => frameWord (x.1.stateRecord b x.2.2) (x.1.edgeRecord x.2.1))
      (fun x => (sidedEquation side x.1 b x.2.1 x.2.2).word) :=
  let parts := WordQuery.id (fun x : EdgeState b => frameWord (x.1.stateRecord b x.2.2) (x.1.edgeRecord x.2.1))
  let s := parts.left.left
  let e := parts.right.left
  let left := parts.right.right.left
  let right := parts.right.right.right.left
  let v : WordQuery _ (fun x : EdgeState b =>
      natWord (if side then (x.1.G.rootEnds x.1.T x.1.r x.2.1).2.val else (x.1.G.rootEnds x.1.T x.1.r x.2.1).1.val)) :=
    ((WordQuery.const _ [side]).choose right left).castOutput fun x => by cases side <;> rfl
  (WordQuery.const _ [false]).pair ((WordQuery.const _ [side]).pair (v.pair (e.pair s))) |>.castOutput fun x => by
    cases side <;> rfl

end BoundedWeights.ThinInput
