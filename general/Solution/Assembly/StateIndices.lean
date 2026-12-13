module

public import Solution.Assembly.BoxedEncoding
public import Solution.Assembly.StateBatch
public import Solution.Assembly.Hierarchy
import Solution.Optimization.RationalQueries
import Solution.Ascending.EligibilityEncoding
import Solution.Machines.SelectionQueries
import Mathlib.Tactic

/-! A state key is a cluster and its physical exit mask. The boxed guide
decides whether the keys at proper clusters may be entered in the table. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Assembly
open Graph Frontier

structure AssemblyBase where
  G : Graph
  d : Guide G
  g : Guide G
  hn : 0 < G.n
  hd : ∀ e, 0 ≤ d e
  normal : G.normal
  boxed : G.boxed (realPoint g)

namespace AssemblyBase

variable (a : AssemblyBase)

@[reducible, expose] def parsed : Word := frameWord (graphWord a.G) (frameWord (vectorWord a.d) (vectorWord a.g))

end AssemblyBase

structure StateKey (G : Graph) where
  cluster : Shore G
  exits : Edges G

namespace StateKey
variable {G : Graph} (k : StateKey G)

@[reducible, expose] def word : Word := frameWord (setWord k.cluster) (setWord k.exits)

@[reducible, expose] def state (H : Edges G) : State G := ⟨k.cluster,k.exits,H⟩

end StateKey

structure IndexJob where
  a : AssemblyBase
  key : StateKey a.G
  cluster : key.cluster ∈ a.G.clusters a.d

namespace IndexJob
variable (x : IndexJob)

abbrev G := x.a.G
abbrev C := x.key.cluster
abbrev X := x.key.exits

@[reducible, expose] def word : Word := frameWord x.key.word x.a.parsed

@[expose] def valid : Prop := x.G.stateIndex x.a.d (realPoint x.a.g) x.C x.X

def test : WordQuery word (fun x => [decide x.valid]) :=
  let raw := WordQuery.id word
  let G := raw.right.left
  let C := raw.left.left
  let X := raw.left.right
  let g := raw.right.right.right
  let n := G.vertexTicks (G := fun x : IndexJob => x.G)
  let m := G.edgeTicks (G := fun x : IndexJob => x.G)
  let allC := C.equalMaskBit n.univMask
  let allE : WordQuery word (fun x => setWord (univ : Edges x.G)) := m.univMask
  let external := G.cutMask allE C
  let narrow := X.subsetBit external
  let mass := external.sumOn g
  let low : WordQuery word (fun x => [decide (x.G.mass (realPoint x.a.g) (x.G.cut univ x.C) ≤ 201/100)]) :=
    (((WordQuery.const word (ratWord (201/100))).lessRat mass).notBit).castOutput fun x => by
      have hMass : (∑ e ∈ x.G.cut univ x.C,x.a.g e : ℚ) ≤ 201/100 ↔
          x.G.mass (realPoint x.a.g) (x.G.cut univ x.C) ≤ 201/100 := by
        have hh := Rat.cast_le (K := ℝ) (p := ∑ e ∈ x.G.cut univ x.C,x.a.g e) (q := 201/100)
        push_cast at hh
        exact hh.symm
      have hL : (!(decide ((201 : ℚ)/100 < ∑ e ∈ x.G.cut univ x.C,x.a.g e))) =
          decide (x.G.mass (realPoint x.a.g) (x.G.cut univ x.C) ≤ 201/100) := by
        apply Bool.eq_iff_iff.mpr
        by_cases h : (∑ e ∈ x.G.cut univ x.C,x.a.g e : ℚ) ≤ 201/100
        · have hnot : ¬ (201 : ℚ)/100 < ∑ e ∈ x.G.cut univ x.C,x.a.g e := not_lt_of_ge h
          have hTrue := hMass.mp h
          simp [hnot,hTrue]
        · have hlt : (201 : ℚ)/100 < ∑ e ∈ x.G.cut univ x.C,x.a.g e := lt_of_not_ge h
          have hFalse := fun hh => h (hMass.mpr hh)
          simp [hlt,lt_of_not_ge hFalse]
      exact congrArg (fun b => [b]) hL
  let two := X.maskTicks.natValue.eqNat (WordQuery.const word (natWord 2))
  let zero := X.maskTicks.natValue.eqNat (WordQuery.const word (natWord 0))
  let big := (WordQuery.const word (natWord 1)).compareNat C.maskTicks.natValue
  let proper := low.andBit (narrow.andBit two)
  (big.andBit ((allC.andBit zero).orBit (allC.notBit.andBit proper))).castOutput fun x => by
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    rw [show decide x.valid = true ↔ x.valid from Iff.of_eq decide_eq_true_eq]
    have hcard : decide (1 < x.key.cluster.card) = true ↔ 2 ≤ x.C.card := Iff.of_eq decide_eq_true_eq
    by_cases hC : x.key.cluster = univ
    · have hC' : x.C = univ := hC
      unfold valid stateIndex
      rw [ite_eq_left hC']
      have hR : univ ∈ x.G.clusters x.a.d := hC ▸ x.cluster
      simp only [hR,x.cluster,true_and,hC,decide_true,Bool.true_and,Bool.not_true,Bool.false_and,
        Bool.or_false,Bool.and_eq_true_iff]
      exact and_congr (Iff.of_eq decide_eq_true_eq) ((Iff.of_eq decide_eq_true_eq).trans Finset.card_eq_zero)
    · have hC' : x.C ≠ univ := hC
      unfold valid stateIndex
      rw [ite_eq_right hC']
      simp only [x.cluster,true_and,hC,decide_false,Bool.false_and,Bool.not_false,Bool.true_and,
        Bool.false_or,Bool.and_eq_true_iff]
      exact and_congr hcard
        (and_congr (Iff.of_eq decide_eq_true_eq) (and_congr (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq)))

@[expose] def smallerTable (table : List (State x.G)) : List (State x.G) :=
  table.filter (fun t => decide (t.cluster ⊂ x.C))

@[reducible, expose] def frontierInput (table : List (State x.G))
    (hTable : ∀ t ∈ table,x.G.stateIndex x.a.d (realPoint x.a.g) t.cluster t.exits ∧
      x.G.statePurchase t.cluster t.exits t.bought) (h : x.valid) : FrontierInput where
  G := x.G
  d := x.a.d
  C := x.C
  X := x.X
  table := x.smallerTable table
  g := x.a.g
  hN := x.a.hn
  hD := x.a.hd
  normal := x.a.normal
  boxed := x.a.boxed
  stateIndex := h
  stateTable t ht := by
    have hh := List.mem_filter.mp ht
    exact ⟨of_decide_eq_true hh.2,hTable t hh.1⟩

end IndexJob
end WeightedECSS.Assembly
