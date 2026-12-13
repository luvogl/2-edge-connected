module

public import Model

/-! Induced connectivity, biconnected blocks and attachment extremes on a path quotient. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Graph

variable (G : Graph)

abbrev Groups (G : Graph) := Finset (Shore G)

/-- Labels joining different components, with arbitrary original prices. -/
@[expose] def exterior (P : Edges G) : Edges G :=
  univ.filter fun e => ¬ G.joined P (G.ends e).1 (G.ends e).2

theorem betweenChildren_iff_exterior (P X : Edges G) :
    G.betweenChildren P X ↔ X ⊆ G.exterior P := by
  simp [betweenChildren,exterior,Finset.subset_iff]

@[expose] def adjacent (X : Edges G) (C D : Shore G) :=
  C ≠ D ∧ ∃ e ∈ X, ∃ b : Bool, (G.arcEnds (e,b)).1 ∈ C ∧ (G.arcEnds (e,b)).2 ∈ D
@[expose] def qConnected (X : Edges G) (B : Groups G) :=
  ∀ S ⊆ B, S.Nonempty → S ≠ B → ∃ C ∈ S, ∃ D ∈ B \ S, G.adjacent X C D
@[expose] def qBlockCore (X : Edges G) (B : Groups G) :=
  2 ≤ B.card ∧ G.qConnected X B ∧ ∀ C ∈ B, G.qConnected X (B.erase C)
@[expose] def block (P X : Edges G) (B : Groups G) :=
  B ⊆ G.components P ∧ G.qBlockCore X B ∧
  ∀ D ⊆ G.components P, B ⊆ D → G.qBlockCore X D → B = D
@[expose] def positions (X : Edges G) (v : Shore G) (B : Groups G) : Shore G :=
  univ.filter fun u => u ∈ v ∧ ∃ e ∈ X, ∃ b : Bool, (G.arcEnds (e,b)).1 = u ∧ (G.arcEnds (e,b)).2 ∈ B.biUnion id
@[expose] def extremes (P X Y : Edges G) (v : Shore G) (B : Groups G) :=
  ∃ u ∈ G.positions Y v B, ∃ w ∈ G.positions Y v B,
    ∀ a ∈ G.positions X v B, a = u ∨ a = w ∨ G.onPath P (G.path P u w) a
@[expose] def retained (P X Y : Edges G) := Y ⊆ X ∧ ∀ B, G.block P X B →
  G.qBlockCore Y B ∧ (∀ v ∈ B, G.extremes P X Y v (B.erase v)) ∧
  (B.card = 2 → 2 ≤ (X.filter (fun e => (G.ends e).1 ∈ B.biUnion id ∧
     (G.ends e).2 ∈ B.biUnion id)).card → 2 ≤ (Y.filter (fun e =>
     (G.ends e).1 ∈ B.biUnion id ∧ (G.ends e).2 ∈ B.biUnion id)).card)
@[expose] def neighborGroup (P X : Edges G) (v : Shore G) (Z : Groups G) :=
  Z ⊆ (G.components P).erase v ∧ G.qConnected X Z ∧ (∃ u ∈ Z, G.adjacent X v u) ∧
  ∀ a ∈ Z, ∀ b ∈ (G.components P).erase v, G.adjacent X a b → b ∈ Z

end WeightedECSS.Graph
