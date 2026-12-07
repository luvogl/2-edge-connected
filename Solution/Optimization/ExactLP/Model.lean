module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Lattice.Nat

/-!
# Forest augmentation

Vertices and edge labels are indexed independently. Parallel links can be bought
separately and each label can be bought once. As in the manuscript we discard
loops. A free edge belongs to a forest exactly when it is the sole free edge
crossing some shore. All cut families below retain their row indices, including
complementary shores with identical coefficients.

The finite algorithms take rational guides. The same integer row system also
defines the polytope over the reals.
-/

@[expose] public section

set_option autoImplicit false

namespace BoundedWeights.ExactLP

def crossesShore {n : ℕ} (U : Finset (Fin n)) (ends : Fin n × Fin n) : Prop :=
  (ends.1 ∈ U ∧ ends.2 ∉ U) ∨ (ends.2 ∈ U ∧ ends.1 ∉ U)

structure Instance where
  n : ℕ
  f : ℕ
  m : ℕ
  two_vertices : 2 ≤ n
  free : Fin f → Fin n × Fin n
  link : Fin m → Fin n × Fin n
  link_loopless : ∀ e, (link e).1 ≠ (link e).2
  forest : ∀ e, ∃ U : Finset (Fin n), ∀ i, crossesShore U (free i) ↔ i = e

abbrev Shore (G : Instance) := Finset (Fin G.n)
abbrev Purchase (G : Instance) := Finset (Fin G.m)
abbrev Point (G : Instance) := Fin G.m → ℚ
abbrev Edge (G : Instance) := Fin G.f ⊕ Fin G.m

namespace Instance

def crosses (G : Instance) (U : Shore G) (ends : Fin G.n × Fin G.n) : Prop :=
  crossesShore U ends

def Proper (G : Instance) (U : Shore G) : Prop := U.Nonempty ∧ U ≠ Finset.univ

open Classical in
noncomputable def cutFree (G : Instance) (U : Shore G) : Finset (Fin G.f) :=
  Finset.univ.filter fun e => G.crosses U (G.free e)

open Classical in
noncomputable def cutLinks (G : Instance) (U : Shore G) : Purchase G :=
  Finset.univ.filter fun e => G.crosses U (G.link e)

def mass (G : Instance) (x : Point G) (A : Purchase G) : ℚ := ∑ e ∈ A, x e

def cost (G : Instance) (x : Point G) : ℚ := ∑ e, x e

def incidence (G : Instance) (A : Purchase G) : Point G :=
  fun e => if e ∈ A then 1 else 0

/-- In an undirected graph two vertices are connected iff no separating shore
has an empty cut. Restricting the edge labels permits deletions and contractions
to be described without quotient types. -/
def freeConnected (G : Instance) (F : Finset (Fin G.f)) (v w : Fin G.n) : Prop :=
  ∀ U : Shore G, v ∈ U → w ∉ U → ((G.cutFree U) ∩ F).Nonempty

open Classical in
noncomputable def components (G : Instance) : Finset (Shore G) :=
  Finset.univ.image fun v => Finset.univ.filter (G.freeConnected Finset.univ v)

noncomputable def leaves (G : Instance) (C : Shore G) : Shore G :=
  C.filter fun v => (G.cutFree {v}).card = 1

def internal (G : Instance) (C : Shore G) : Purchase G :=
  Finset.univ.filter fun e => (G.link e).1 ∈ C ∧ (G.link e).2 ∈ C

open Classical in
noncomputable def external (G : Instance) : Purchase G :=
  Finset.univ.filter fun e => ¬ G.freeConnected Finset.univ (G.link e).1 (G.link e).2

def Augments (G : Instance) (A : Purchase G) : Prop :=
  ∀ U : Shore G, G.Proper U → 2 ≤ (G.cutFree U).card + (G.cutLinks U ∩ A).card

noncomputable def opt (G : Instance) : ℕ :=
  sInf {t : ℕ | ∃ A : Purchase G, G.Augments A ∧ A.card = t}

def ends (G : Instance) : Edge G → Fin G.n × Fin G.n := Sum.elim G.free G.link

def installed (G : Instance) (A : Purchase G) : Finset (Edge G) :=
  Finset.disjSum Finset.univ A

open Classical in
noncomputable def edgeCut (G : Instance) (E : Finset (Edge G)) (U : Shore G) :=
  E.filter fun e => G.crosses U (G.ends e)

def Connected (G : Instance) (E : Finset (Edge G)) : Prop :=
  ∀ U : Shore G, G.Proper U → (G.edgeCut E U).Nonempty

def CompletesTree (G : Instance) (Q : Purchase G) : Prop :=
  G.Connected (G.installed Q) ∧ G.f + Q.card + 1 = G.n

open Classical in
/-- In a tree, the unique path consists of the edges whose removal separates
the two endpoints. A singleton cut identifies each such edge by label. -/
noncomputable def treePath (G : Instance) (Q : Purchase G) (ends : Fin G.n × Fin G.n) :
    Finset (Edge G) :=
  (G.installed Q).filter fun e =>
    ∃ U : Shore G, G.crosses U ends ∧ G.edgeCut (G.installed Q) U = {e}

end Instance

/-- The lower and upper box rows have separate indices. -/
inductive RowIndex (G : Instance) where
  | cut (U : Shore G)
  | lower (e : Fin G.m)
  | upper (e : Fin G.m)
  deriving DecidableEq

structure Row (G : Instance) where
  coeff : Fin G.m → ℤ
  rhs : ℤ

def Row.Holds {G : Instance} {K : Type*} [Field K] [LinearOrder K]
    (r : Row G) (x : Fin G.m → K) : Prop :=
  (r.rhs : K) ≤ ∑ e, (r.coeff e : K) * x e

def halfCeil (a : ℤ) : ℤ := -((-a) / 2)

namespace Instance

def validIndex (G : Instance) : RowIndex G → Prop
  | .cut U => G.Proper U
  | .lower _ | .upper _ => True

noncomputable def baseRow (G : Instance) : RowIndex G → Row G
  | .cut U => ⟨fun e => if e ∈ G.cutLinks U then 1 else 0, 2 - ((G.cutFree U).card : ℤ)⟩
  | .lower i => ⟨fun e => if e = i then 1 else 0, 0⟩
  | .upper i => ⟨fun e => if e = i then -1 else 0, -1⟩

noncomputable def halfRow (G : Instance) (I : Finset (RowIndex G)) : Row G :=
  ⟨fun e => halfCeil (∑ i ∈ I, (G.baseRow i).coeff e),
   halfCeil (∑ i ∈ I, (G.baseRow i).rhs)⟩

def SystemRow (G : Instance) (r : Row G) : Prop :=
  (∃ i, G.validIndex i ∧ G.baseRow i = r) ∨
  ∃ I : Finset (RowIndex G), (∀ i ∈ I, G.validIndex i) ∧ G.halfRow I = r

def BaseFeasible (G : Instance) (x : Point G) : Prop :=
  ∀ i, G.validIndex i → (G.baseRow i).Holds x

def HalfPolytope (G : Instance) {K : Type*} [Field K] [LinearOrder K] (x : Fin G.m → K) : Prop :=
  ∀ r : Row G, G.SystemRow r → r.Holds x

abbrev HalfFeasible (G : Instance) (x : Point G) := G.HalfPolytope x

def CutUpperHalfHolds (G : Instance) (x : Point G) (D : Finset (Shore G)) (B : Purchase G) : Prop :=
  (G.halfRow (D.image .cut ∪ B.image .upper)).Holds x

def Optimal (G : Instance) (x : Point G) : Prop :=
  G.HalfFeasible x ∧ ∀ y : Fin G.m → ℝ, G.HalfPolytope y → (G.cost x : ℝ) ≤ ∑ e, y e

end Instance

/-! Self-delimiting binary words. Vertex lists are explicit, including isolates.
Endpoint pairs are listed in label order and rationals use reduced numerator
and denominator. Output rows are encoded by coefficients, so an exponentially
large family of generating cuts never has to be printed. -/

abbrev Word := List Bool

def natWord (n : ℕ) : Word :=
  let bits := Computability.encodeNat n
  List.replicate bits.length true ++ [false] ++ bits

def intWord (z : ℤ) : Word := decide (z < 0) :: natWord z.natAbs

def ratWord (q : ℚ) : Word := intWord q.num ++ natWord q.den

def graphWord (G : Instance) : Word :=
  let edgeWord := fun (p : Fin G.n × Fin G.n) => natWord p.1.val ++ natWord p.2.val
  List.replicate G.n true ++ [false] ++ natWord G.f ++ natWord G.m ++
    (List.ofFn G.free).flatMap edgeWord ++ (List.ofFn G.link).flatMap edgeWord

def pointWord {G : Instance} (x : Point G) : Word := (List.ofFn x).flatMap ratWord

def purchaseWord {G : Instance} (A : Purchase G) : Word :=
  List.ofFn fun e : Fin G.m => decide (e ∈ A)

def shoreWord {G : Instance} (U : Shore G) : Word :=
  List.ofFn fun v : Fin G.n => decide (v ∈ U)

def shoreListWord {G : Instance} (D : List (Shore G)) : Word :=
  natWord D.length ++ D.flatMap (shoreWord (G := G))

def purchaseListWord {G : Instance} (batch : List (Purchase G)) : Word :=
  natWord batch.length ++ batch.flatMap (purchaseWord (G := G))

/-- Keep the first minimum in the fixed order of the candidate routines. -/
def cheapest {G : Instance} : List (Purchase G) → Option (Purchase G)
  | [] => none
  | A :: rest => match cheapest rest with
    | none => some A
    | some B => some (if A.card ≤ B.card then A else B)

def rowWord {G : Instance} (r : Row G) : Word :=
  intWord r.rhs ++ (List.ofFn r.coeff).flatMap intWord

/-- A single deterministic stack Turing machine, with a finite alphabet on
every stack and a uniform polynomial time bound in the bit length of its input. -/
structure PolyMachine extends Turing.TM2ComputableAux Bool Bool where
  finiteAlphabet : ∀ k, Finite (tm.Γ k)
  timeBound : Polynomial ℕ

def PolyMachine.computes (M : PolyMachine) (input output : Word) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (input.map M.inputAlphabet.symm)
    (some (output.map M.outputAlphabet.symm)) (M.timeBound.eval input.length))


/-- Labelled arcs of the bidirected input graph. The Boolean chooses the orientation. -/
abbrev Arc (G : Instance) := Edge G × Bool

namespace Instance

def arcEnds (G : Instance) (a : Arc G) : Fin G.n × Fin G.n :=
  if a.2 then (G.ends a.1).swap else G.ends a.1

def OutArborescence (G : Instance) (r : Fin G.n) (T : Finset (Arc G)) : Prop :=
  (∀ v, (T.filter fun a => (G.arcEnds a).2 = v).card = if v = r then 0 else 1) ∧
  ∀ U : Shore G, U.Nonempty → r ∉ U →
    ∃ a ∈ T, (G.arcEnds a).1 ∉ U ∧ (G.arcEnds a).2 ∈ U

def paidArcs (G : Instance) (T : Finset (Arc G)) : Finset (Arc G) :=
  T.filter fun a => a.1.isRight

def projectArcs (G : Instance) (T : Finset (Arc G)) : Purchase G :=
  Finset.univ.filter fun e => (Sum.inr e, true) ∈ T ∨ (Sum.inr e, false) ∈ T

end Instance

/-- Center 0, leaves 1,2,3, and three links around the leaf triangle. -/
def threeLeafStar : Instance where
  n := 4
  f := 3
  m := 3
  two_vertices := by decide
  free i := (0, i.succ)
  link i := (i.succ, (i + 1).succ)
  link_loopless := by decide
  forest := by
    intro e
    refine ⟨{e.succ}, ?_⟩
    intro i
    have h : (0 : Fin 4) ≠ e.succ := Ne.symm (Fin.succ_ne_zero e)
    simp [crossesShore, h]

/-! ### Sections 1 and 2. Parity and exact separation -/

namespace Instance

/-- The slack at the empty and full shores is zero by convention. -/
noncomputable def cutSlack (G : Instance) (x : Point G) (U : Shore G) : ℚ := by
  classical
  exact if G.Proper U then ((G.cutFree U).card : ℚ) + G.mass x (G.cutLinks U) - 2 else 0

/-- Vertices occurring an odd number of times in the family of shores. -/
def parityShore (G : Instance) (D : Finset (Shore G)) : Shore G :=
  Finset.univ.filter (fun v => (D.filter (fun W => v ∈ W)).card % 2 = 1)

def admissibleFamily (G : Instance) (D : Finset (Shore G)) : Prop :=
  ∀ W ∈ D, G.Proper W

def sameCutParity (G : Instance) (D : Finset (Shore G)) (U : Shore G) : Prop :=
  G.parityShore D = U ∨ G.parityShore D = Finset.univ \ U

noncomputable def familySlack (G : Instance) (x : Point G) (D : Finset (Shore G)) : ℚ :=
  ∑ W ∈ D, G.cutSlack x W

/-- The finite parity-family minimum. Its equality to the attained dual maximum
    over vertex potentials is a theorem in the challenge. -/
noncomputable def leastSlack (G : Instance) (x : Point G) (U : Shore G) : ℚ := by
  classical
  let families := Finset.univ.filter (fun D => G.admissibleFamily D ∧ G.sameCutParity D U)
  let costs := families.image (G.familySlack x)
  exact if h : costs.Nonempty then costs.min' h else 0

def slackPotential (G : Instance) (x : Point G) (p : Fin G.n → ℚ) : Prop :=
  (∑ v, p v) = 0 ∧ ∀ W : Shore G, (∑ v ∈ W, p v) ≤ G.cutSlack x W

/-- Original vertices and the private subdivision vertex of each labelled link. -/
abbrev GadgetVertex (G : Instance) := Sum (Fin G.n) (Fin G.m)

def originalShore (G : Instance) (Y : Finset G.GadgetVertex) : Shore G :=
  Finset.univ.filter (fun v => Sum.inl v ∈ Y)

def firstPathCut (G : Instance) (Y : Finset G.GadgetVertex) : Finset (Fin G.m) :=
  Finset.univ.filter (fun e => decide (Sum.inl (G.link e).1 ∈ Y) ≠ decide (Sum.inr e ∈ Y))

def secondPathCut (G : Instance) (Y : Finset G.GadgetVertex) : Finset (Fin G.m) :=
  Finset.univ.filter (fun e => decide (Sum.inr e ∈ Y) ≠ decide (Sum.inl (G.link e).2 ∈ Y))

noncomputable def pathCutCapacity (G : Instance) (x : Point G) (Y : Finset G.GadgetVertex) : ℚ :=
  (∑ e ∈ G.firstPathCut Y, (1 - x e)) + G.mass x (G.secondPathCut Y)

/-- Degree in the graph containing the free edges and the first half of each
    oriented link. Each private vertex has exactly one incident edge there. -/
def terminalDegree (G : Instance) : G.GadgetVertex → ℕ
  | .inl v =>
      (Finset.univ.filter (fun e : Fin G.f => (G.free e).1 = v)).card +
      (Finset.univ.filter (fun e : Fin G.f => (G.free e).2 = v)).card +
      (Finset.univ.filter (fun e : Fin G.m => (G.link e).1 = v)).card
  | .inr _ => 1

def parityTerminals (G : Instance) : Finset G.GadgetVertex :=
  Finset.univ.filter (fun v => G.terminalDegree v % 2 = 1)

noncomputable def gadgetObjective (G : Instance) (x : Point G)
    (Y : Finset G.GadgetVertex) : ℚ :=
  G.leastSlack x (G.originalShore Y) + G.pathCutCapacity x Y

end Instance

noncomputable section
open Classical

/-! ## Terminal covers and fixed leaf matchings (Sections 4–5 and Appendices A–B) -/

namespace Instance

def allFreeLeaves (G : Instance) : Shore G :=
  Finset.univ.filter fun v => (G.cutFree {v}).card = 1

def terminalDemand (G : Instance) (v : Fin G.n) : ℕ :=
  2 - (G.cutFree {v}).card

def TerminalCover (G : Instance) (J : Finset (Fin G.m)) : Prop :=
  ∀ v, G.terminalDemand v ≤ (J ∩ G.cutLinks {v}).card

def MinimalTerminalCover (G : Instance) (J : Finset (Fin G.m)) : Prop :=
  G.TerminalCover J ∧ ∀ K ⊆ J, G.TerminalCover K → J ⊆ K

def linkEnds (G : Instance) (e : Fin G.m) : Shore G :=
  {(G.link e).1, (G.link e).2}

def freePathVertices (G : Instance) (a b : Fin G.n) : Shore G := by
  classical
  -- For connected a,b the path contains v precisely when deleting v separates a,b.
  exact Finset.univ.filter fun v => v = a ∨ v = b ∨
    ¬ G.freeConnected (Finset.univ.filter fun e =>
      (G.free e).1 ≠ v ∧ (G.free e).2 ≠ v) a b

def linkFreePath (G : Instance) (e : Fin G.m) : Shore G :=
  G.freePathVertices (G.link e).1 (G.link e).2

def supportedLeafPairs (G : Instance) (x : Point G) : Finset (Fin G.m) :=
  Finset.univ.filter fun e => 0 < x e ∧ G.linkEnds e ⊆ G.allFreeLeaves

def LeafMatching (G : Instance) (x : Point G) (J : Finset (Fin G.m)) : Prop :=
  J ⊆ G.supportedLeafPairs x ∧ ∀ v, (J ∩ G.cutLinks {v}).card ≤ 1

def badInternalPairs (G : Instance) (J : Finset (Fin G.m)) : Finset (Fin G.m) :=
  (J \ G.external).filter fun e => (G.cutFree (G.linkFreePath e)).card ≤ 1

def matchingBridges (G : Instance) (J : Finset (Fin G.m)) : Finset (Fin G.m) := by
  classical
  exact J.filter fun e => ∃ U : Shore G, G.cutFree U = ∅ ∧ J ∩ G.cutLinks U = {e}

def nonleafIncidence (G : Instance) (x : Point G) (U : Shore G) : ℚ :=
  ∑ v ∈ U \ G.allFreeLeaves, G.mass x (G.cutLinks {v})

def candidateNonleaves (G : Instance) (E : Finset (Fin G.m)) : Shore G :=
  (E.biUnion G.linkEnds) \ G.allFreeLeaves

def leafSurplus (G : Instance) (x : Point G) (C : Shore G) : ℚ :=
  2 * G.mass x (G.internal C) + G.mass x (G.cutLinks C) - (G.leaves C).card

def treeInternalNonleafMass (G : Instance) (x : Point G) (C : Shore G) : ℚ :=
  G.mass x ((G.internal C).filter fun e => ¬ G.linkEnds e ⊆ G.allFreeLeaves)

def leafInternalNonleafMass (G : Instance) (x : Point G) : ℚ :=
  ∑ C ∈ G.components, G.treeInternalNonleafMass x C

def leafExteriorExcess (G : Instance) (x : Point G) : ℚ :=
  G.mass x G.external - G.components.card

/-- Connectivity on the indicated vertices of the supported internal leaf-pair graph. -/
def leafPairConnected (G : Instance) (x : Point G) (U : Shore G) : Prop :=
  U.Nonempty ∧ ∀ S ⊆ U, S.Nonempty → S ≠ U →
    ∃ e ∈ G.supportedLeafPairs x, e ∉ G.external ∧ G.linkEnds e ⊆ U ∧ e ∈ G.cutLinks S

def DisplaysLeafBipartitions (G : Instance) (x : Point G) (C : Shore G) : Prop :=
  ∀ S ⊆ G.leaves C, G.leafPairConnected x S → G.leafPairConnected x (G.leaves C \ S) →
    ∃ U ⊆ C, U ∩ G.leaves C = S ∧ (G.cutFree U).card = 1

def InternalPerfectMatching (G : Instance) (x : Point G) (C : Shore G)
    (J : Finset (Fin G.m)) : Prop :=
  G.LeafMatching x J ∧ J ⊆ G.internal C ∧ J.biUnion G.linkEnds = G.leaves C

/-- Two exterior labels leave the indicated port sets for different free components. -/
def HasDistinctPortNeighbors (G : Instance) (x : Point G) (C red blue : Shore G) : Prop :=
  ∃ D ∈ G.components, ∃ E ∈ G.components, D ≠ C ∧ E ≠ C ∧ D ≠ E ∧
    (∃ e, 0 < x e ∧ ((G.linkEnds e) ∩ red).Nonempty ∧ ((G.linkEnds e) ∩ D).Nonempty) ∧
    (∃ e, 0 < x e ∧ ((G.linkEnds e) ∩ blue).Nonempty ∧ ((G.linkEnds e) ∩ E).Nonempty)

/-- The final Appendix B preprocessing test. Matched paths meeting in a vertex
already share a bridgeless block. Otherwise one pendant path supplies red ports. -/
def PassesPortTest (G : Instance) (x : Point G) (C : Shore G) : Prop :=
  ∀ J, G.InternalPerfectMatching x C J →
    (∃ e ∈ J, ∃ f ∈ J, e ≠ f ∧ ((G.linkFreePath e) ∩ G.linkFreePath f).Nonempty) ∨
    (∃ e ∈ J, if (G.leaves C).card = 2 then
      G.HasDistinctPortNeighbors x C {(G.link e).1} {(G.link e).2}
    else (G.cutFree (G.linkFreePath e)).card = 1 ∧
      G.HasDistinctPortNeighbors x C (G.linkFreePath e) ((J.erase e).biUnion G.linkFreePath))

/-- Isolates are processed at cost zero. On the other components these are the
four survival tests and the final matching-port test of Appendix B. -/
def untreatedTrees (G : Instance) (x : Point G) : Finset (Shore G) := by
  classical
  exact G.components.filter fun C =>
    G.leafPairConnected x (G.leaves C) ∧ Even (G.leaves C).card ∧
    G.DisplaysLeafBipartitions x C ∧
    G.leafSurplus x C + 6 * G.treeInternalNonleafMass x C < 1 ∧ G.PassesPortTest x C

def untreatedSurplus (G : Instance) (x : Point G) : ℚ :=
  ∑ C ∈ G.untreatedTrees x, G.leafSurplus x C

/-- Free edges protected by the paths of the purchased internal leaf pairs. -/
def protectedByPairs (G : Instance) (J : Finset (Fin G.m)) : Finset (Fin G.f) := by
  classical
  exact Finset.univ.filter fun e => ∃ i ∈ J,
    (G.free e).1 ∈ G.linkFreePath i ∧ (G.free e).2 ∈ G.linkFreePath i

/-- Preimages of the residual vertices after contracting the protected edges. -/
def contractedCells (G : Instance) (J : Finset (Fin G.m)) : Finset (Shore G) := by
  classical
  exact Finset.univ.image fun v => Finset.univ.filter (G.freeConnected (G.protectedByPairs J) v)

def eliminatedLinks (G : Instance) (J : Finset (Fin G.m)) : Finset (Fin G.m) := by
  classical
  exact Finset.univ.filter fun e => G.freeConnected (G.protectedByPairs J) (G.link e).1 (G.link e).2

/-- A residual isolate is subsequently split into two leaves. -/
def splitResidualLeafCount (G : Instance) (J : Finset (Fin G.m)) : ℕ :=
  ∑ C ∈ G.contractedCells J, (2 - (G.cutFree C).card)

def residualNonleafIncidence (G : Instance) (x : Point G) (J : Finset (Fin G.m)) : ℚ :=
  ∑ C ∈ (G.contractedCells J).filter (fun U => 2 ≤ (G.cutFree U).card),
    G.mass x (G.cutLinks C)

end Instance

/-- A finite distribution on purchases. The algorithms encode rational weights,
and the convex-hull statement also uses real weights. -/
structure CoverMixture (G : Instance) (K : Type := ℚ) [AddCommMonoidWithOne K] [LE K] where
  atoms : Finset (Finset (Fin G.m))
  weight : Finset (Fin G.m) → K
  nonneg : ∀ J ∈ atoms, 0 ≤ weight J
  total : ∑ J ∈ atoms, weight J = 1

def CoverMixture.marginal {G : Instance} {K : Type} [AddCommMonoidWithOne K] [LE K]
    (μ : CoverMixture G K) (e : Fin G.m) : K :=
  ∑ J ∈ μ.atoms.filter (fun J => e ∈ J), μ.weight J

/-- The graph obtained by splitting each isolate into two vertices joined by a free edge.
Each original label has one distinct copy for every choice of its two lifted ends. -/
structure IsolateSplit (G H : Instance) (π : Fin H.n → Fin G.n) (ρ : Fin H.m → Fin G.m) : Prop where
  vertexFibers : ∀ v, (Finset.univ.filter fun a => π a = v).card =
    if (G.cutFree {v}).card = 0 then 2 else 1
  freeCopies : ∀ a b, a ≠ b →
    (H.cutFree {a} ∩ H.cutFree {b}).card =
      if π a = π b then 1 else (G.cutFree {π a} ∩ G.cutFree {π b}).card
  projects : ∀ i, (π (H.link i).1, π (H.link i).2) = G.link (ρ i)
  linkCopies : ∀ e a b, π a = (G.link e).1 → π b = (G.link e).2 →
    (Finset.univ.filter fun i => ρ i = e ∧ H.link i = (a,b)).card = 1

def splitPoint (G H : Instance) (ρ : Fin H.m → Fin G.m) (x : Point G) : Point H :=
  fun i => x (ρ i) / (Finset.univ.filter fun j => ρ j = ρ i).card

namespace Instance

/-- Each new label crosses a cut having only one installed edge when it is bought. -/
def BridgeRepair (G : Instance) (initial A : Purchase G) : Prop :=
  ∃ extra : List (Fin G.m), extra.Nodup ∧ Disjoint initial extra.toFinset ∧
    A = initial ∪ extra.toFinset ∧
    ∀ (before after : List (Fin G.m)) (e : Fin G.m), extra = before ++ e :: after →
      ∃ U : Shore G, G.Proper U ∧ e ∈ G.cutLinks U ∧
        (G.cutFree U).card + ((initial ∪ before.toFinset) ∩ G.cutLinks U).card = 1

/-- Duplicate copies of split labels pay for the original graph's bridge repairs. -/
def RepairsProjection (G H : Instance) (ρ : Fin H.m → Fin G.m)
    (B : Purchase H) (A : Purchase G) : Prop :=
  G.BridgeRepair (B.image ρ) A ∧ G.Augments A ∧ A.card ≤ B.card

end Instance
end

/-- Undirected endpoint preservation along a quotient map. -/
def projectsEnds {n k : ℕ} (π : Fin n → Fin k) (original : Fin n × Fin n)
    (residual : Fin k × Fin k) : Prop :=
  (π original.1, π original.2) = residual ∨ (π original.2, π original.1) = residual

/-- Contract connected free subtrees, discard loops, and retain every surviving
free edge and paid label, including parallel labels. The injections point from
residual labels to their original labels. -/
structure FreeContraction (G H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m) : Prop where
  onto : Function.Surjective π
  connectedFibers : ∀ a b, π a = π b →
    G.freeConnected (Finset.univ.filter fun i => π (G.free i).1 = π (G.free i).2) a b
  freeInj : Function.Injective κ
  linkInj : Function.Injective ι
  freeEnds : ∀ i, projectsEnds π (G.free (κ i)) (H.free i)
  linkEnds : ∀ i, projectsEnds π (G.link (ι i)) (H.link i)
  allFree : ∀ e, π (G.free e).1 ≠ π (G.free e).2 → ∃ i, κ i = e
  allLinks : ∀ e, π (G.link e).1 ≠ π (G.link e).2 → ∃ i, ι i = e

def liftContractionIndex {G H : Instance} (π : Fin G.n → Fin H.n)
    (ι : Fin H.m → Fin G.m) : RowIndex H → RowIndex G
  | .cut U => .cut (Finset.univ.filter fun v => π v ∈ U)
  | .lower i => .lower (ι i)
  | .upper i => .upper (ι i)

/-- A finite list recording each atom and its weight once, in any order. -/
def CoverMixture.IsListing {G : Instance} (μ : CoverMixture G)
    (entries : List (Purchase G × ℚ)) : Prop :=
  (entries.map Prod.fst).Nodup ∧ (entries.map Prod.fst).toFinset = μ.atoms ∧
    ∀ entry ∈ entries, entry.2 = μ.weight entry.1

def coverListWord {G : Instance} (entries : List (Purchase G × ℚ)) : Word :=
  natWord entries.length ++ entries.flatMap (fun entry => purchaseWord entry.1 ++ ratWord entry.2)

noncomputable section
open Classical

/-! ## Exterior groups, leaf classes and block sampling (Sections 6–7 and Appendices C–D) -/

namespace Instance

/-- Outside a deleted free component, paths may use free edges and positive-mass links. -/
def outsideAdjacent (G : Instance) (x : Point G) (C : Shore G) (u v : Fin G.n) : Prop :=
  u ∉ C ∧ v ∉ C ∧
    ((∃ i, G.free i = (u, v) ∨ G.free i = (v, u)) ∨
     (∃ e, 0 < x e ∧ (G.link e = (u, v) ∨ G.link e = (v, u))))

/-- Components remaining after deleting C, using all free edges and the guide's support. -/
def outsideComponents (G : Instance) (x : Point G) (C : Shore G) : Finset (Shore G) :=
  let outside := Finset.univ \ C
  outside.image fun u => outside.filter fun v =>
    Relation.ReflTransGen (G.outsideAdjacent x C) u v

/-- Each component outside C gives one group of positive-mass labels incident at C. -/
def attachmentGroups (G : Instance) (x : Point G) (C : Shore G) :
    Finset (Finset (Fin G.m)) :=
  ((G.outsideComponents x C).image fun U =>
    (G.cutLinks C ∩ G.cutLinks U).filter fun e => 0 < x e).erase ∅

/-- Equivalence classes of supported exterior labels generated by sharing a group.
This is the edge partition into quotient blocks, including parallel-edge dyads. -/
def exteriorBlocks (G : Instance) (x : Point G) : Finset (Finset (Fin G.m)) := by
  classical
  let E := G.external.filter fun e => 0 < x e
  let sameGroup := fun e f => ∃ C ∈ G.components, ∃ I ∈ G.attachmentGroups x C, e ∈ I ∧ f ∈ I
  exact E.image fun e => E.filter fun f => Relation.ReflTransGen sameGroup e f

def blockVertices (G : Instance) (B : Finset (Fin G.m)) : Finset (Shore G) :=
  G.components.filter fun C => (G.cutLinks C ∩ B).Nonempty

def blockExcess (G : Instance) (x : Point G) : ℚ :=
  G.leafExteriorExcess x - ((G.exteriorBlocks x).card - (1 : ℚ))

/-- Components of the graph of supported internal leaf pairs, including isolated leaves. -/
def leafPairComponents (G : Instance) (x : Point G) (C : Shore G) : Finset (Shore G) := by
  classical
  exact (G.leaves C).powerset.filter fun D => G.leafPairConnected x D ∧
    ∀ U ⊆ G.leaves C, D ⊆ U → G.leafPairConnected x U → U = D

def anchorlessComponents (G : Instance) (x : Point G) (C : Shore G) : Finset (Shore G) := by
  classical
  exact (G.leafPairComponents x C).filter fun D =>
    ∀ e ∈ G.cutLinks C, 0 < x e → Disjoint (G.linkEnds e) D

def anchorlessLeaves (G : Instance) (x : Point G) (C : Shore G) : Shore G :=
  (G.anchorlessComponents x C).biUnion id

def anchorlessCount (G : Instance) (x : Point G) : ℕ :=
  ∑ C ∈ G.components, (G.anchorlessComponents x C).card

def countedGroupCount (G : Instance) (x : Point G) : ℕ :=
  ∑ C ∈ G.components.filter (fun C => 2 ≤ (G.attachmentGroups x C).card ∨
    (G.anchorlessComponents x C).Nonempty), (G.attachmentGroups x C).card

def noLeafLinks (G : Instance) (C : Shore G) : Finset (Fin G.m) :=
  (G.internal C).filter fun e => Disjoint (G.linkEnds e) G.allFreeLeaves

def noLeafMass (G : Instance) (x : Point G) : ℚ :=
  ∑ C ∈ G.components, G.mass x (G.noLeafLinks C)

/-- One-leaf links whose unique leaf lies in D. -/
def oneLeafMass (G : Instance) (x : Point G) (C D : Shore G) : ℚ :=
  G.mass x ((G.internal C).filter fun e =>
    (G.linkEnds e ∩ G.allFreeLeaves).card = 1 ∧ (G.linkEnds e ∩ G.allFreeLeaves) ⊆ D)

def anchoredOneMass (G : Instance) (x : Point G) : ℚ :=
  ∑ C ∈ G.components, G.oneLeafMass x C (G.leaves C \ G.anchorlessLeaves x C)

def anchorlessOneMass (G : Instance) (x : Point G) : ℚ :=
  ∑ C ∈ G.components, G.oneLeafMass x C (G.anchorlessLeaves x C)

def pairMassIn (G : Instance) (x : Point G) (C D : Shore G) : ℚ :=
  G.mass x ((G.internal C).filter fun e => G.linkEnds e ⊆ D)

/-- Appendix D's weighted purchase on the quotient and the purchases that expand it.
For each restored tree, join the installed pieces within each outside component and
protect its free edges by local tree augmentation. All sets use original labels. -/
structure ContractionExpansion (G : Instance) (x : Point G) (H : Finset (Shore G))
    (J A : Purchase G) : Prop where
  noLoops : ∀ C ∈ H, Disjoint J (G.internal C)
  contractedCuts : ∀ U : Shore G, G.Proper U → (∀ C ∈ H, C ⊆ U ∨ Disjoint C U) →
    2 ≤ (G.cutFree U).card + (G.cutLinks U ∩ J).card
  weightedCost : (J.card : ℚ) + (∑ C ∈ H, ((J ∩ G.cutLinks C).card : ℚ)) / 2 ≤
    2 * G.cost x - 2 * (∑ C ∈ H, G.mass x (G.internal C)) + (∑ C ∈ H, G.mass x (G.cutLinks C))
  expansion : ∃ join repair : Shore G → Purchase G,
    A = J ∪ H.biUnion (fun C => join C ∪ repair C) ∧
    ∀ C ∈ H,
      let installedPieces := (G.outsideComponents (G.incidence J) C).card
      let degree := (J ∩ G.cutLinks C).card
      2 * installedPieces ≤ degree ∧
      (join C).card + (G.attachmentGroups x C).card ≤ installedPieces ∧
      join C ⊆ G.external \ G.cutLinks C ∧
      G.outsideComponents (G.incidence (J ∪ join C)) C = G.outsideComponents x C ∧
      repair C ⊆ G.internal C ∪ G.cutLinks C ∧
      ((repair C).card : ℚ) ≤ (7 / 4) * (G.mass x (G.internal C) + G.mass x (G.cutLinks C)) ∧
      ∀ U : Shore G, (∃ i ∈ G.cutFree U, (G.free i).1 ∈ C) →
        2 ≤ (G.cutFree U).card + (G.cutLinks U ∩ (J ∪ join C ∪ repair C)).card
  supported : ∀ e ∈ A, 0 < x e
  augments : G.Augments A
  expansionCost : (A.card : ℚ) ≤ J.card +
    ∑ C ∈ H, (((J ∩ G.cutLinks C).card : ℚ) / 2 - (G.attachmentGroups x C).card +
      (7 / 4) * (G.mass x (G.internal C) + G.mass x (G.cutLinks C)))

def ConcentrationCandidate (G : Instance) (x : Point G) (H : Finset (Shore G))
    (A : Purchase G) : Prop :=
  ∃ J, G.ContractionExpansion x H J A

end Instance

/-- The chosen trees are disjoint components, so the vertex mask of their union
identifies the whole family. The same machine works for every choice of trees. -/
def ConcentratesOnTrees (machine : PolyMachine) : Prop :=
  ∀ (G : Instance) (x : Point G), G.HalfFeasible x →
    ∀ H : Finset (Shore G), H ⊆ G.components → ∃ A : Purchase G,
      machine.computes (graphWord G ++ pointWord x ++ shoreWord (G := G) (H.biUnion id))
        (purchaseWord A) ∧ G.ConcentrationCandidate x H A ∧
      (∑ C ∈ H, (G.mass x (G.internal C) / 4 - 11 * G.mass x (G.cutLinks C) / 4 +
        (G.attachmentGroups x C).card)) ≤ 2 * G.cost x - A.card

/-- A finite rational sample for one exterior block. Each atom records installed
labels, marked attachment vertices and the integer overflow at each free tree. -/
structure ExteriorBlockSample (G : Instance) where
  count : ℕ
  weight : Fin count → ℚ
  positive : ∀ a, 0 < weight a
  total : ∑ a, weight a = 1
  installed : Fin count → Finset (Fin G.m)
  marked : Fin count → Shore G
  overflow : Fin count → Shore G → ℕ

namespace ExteriorBlockSample

def mean {G : Instance} (μ : ExteriorBlockSample G) (f : Fin μ.count → ℚ) : ℚ :=
  ∑ a, μ.weight a * f a

def markProbability {G : Instance} (μ : ExteriorBlockSample G) (v : Fin G.n) : ℚ :=
  μ.mean fun a => if v ∈ μ.marked a then 1 else 0

def labelProbability {G : Instance} (μ : ExteriorBlockSample G) (e : Fin G.m) : ℚ :=
  μ.mean fun a => if e ∈ μ.installed a then 1 else 0

end ExteriorBlockSample

namespace Instance

abbrev BlockLaws (G : Instance) := Finset (Fin G.m) → ExteriorBlockSample G

/-- An outcome picks one atom from each exterior block's sample. -/
abbrev BlockDraw (G : Instance) (x : Point G) (laws : G.BlockLaws) :=
  (B : {B // B ∈ G.exteriorBlocks x}) → Fin (laws B.val).count

def drawWeight (G : Instance) (x : Point G) (laws : G.BlockLaws)
    (ω : G.BlockDraw x laws) : ℚ :=
  ∏ B, (laws B.val).weight (ω B)

def drawnLabels (G : Instance) (x : Point G) (laws : G.BlockLaws)
    (ω : G.BlockDraw x laws) : Finset (Fin G.m) :=
  Finset.univ.biUnion fun B => (laws B.val).installed (ω B)

def internalMarkProbability (G : Instance) (x : Point G) (laws : G.BlockLaws)
    (v : Fin G.n) : ℚ :=
  1 - ∑ B ∈ G.exteriorBlocks x, (laws B).markProbability v

abbrev CoverMarks (G : Instance) := Purchase G → Fin G.n → Option (Fin G.m)

/-- The marks select one bought incidence at each leaf of each reference cover.
The reference may have marginals dominated by the supplied guide, as after a split. -/
def MarkedTerminalCover (G : Instance) (x : Point G) (μ : CoverMixture G)
    (mark : G.CoverMarks) : Prop :=
  (∀ J ∈ μ.atoms, G.TerminalCover J) ∧ (∀ e, μ.marginal e ≤ x e) ∧
  ∀ J ∈ μ.atoms, ∀ v ∈ G.allFreeLeaves, ∃ e ∈ J, v ∈ G.linkEnds e ∧ mark J v = some e

/-- Mark the smallest bought incidence at each leaf. This applies directly to the
dominated cover distribution obtained by splitting the original isolates. -/
theorem markTerminalCover (G : Instance) (x : Point G) (μ : CoverMixture G)
    (hc : ∀ J ∈ μ.atoms, G.TerminalCover J) (hm : ∀ e, μ.marginal e ≤ x e) :
    ∃ mark : G.CoverMarks, G.MarkedTerminalCover x μ mark := by
  classical
  let mark : G.CoverMarks := fun J v =>
    if h : (J ∩ G.cutLinks {v}).Nonempty then some ((J ∩ G.cutLinks {v}).min' h) else none
  refine ⟨mark, hc, hm, ?_⟩
  intro J hJ v hv
  have leaf : (G.cutFree {v}).card = 1 := (Finset.mem_filter.mp hv).2
  have positive : 0 < (J ∩ G.cutLinks {v}).card := by
    simpa [terminalDemand, leaf] using hc J hJ v
  have nonempty := Finset.card_pos.mp positive
  let e := (J ∩ G.cutLinks {v}).min' nonempty
  have he : e ∈ J ∩ G.cutLinks {v} := Finset.min'_mem _ nonempty
  obtain ⟨bought, incident⟩ := Finset.mem_inter.mp he
  refine ⟨e, bought, ?_, by simp [mark, nonempty, e]⟩
  have cross : G.crosses {v} (G.link e) := (Finset.mem_filter.mp incident).2
  rcases cross with ⟨left, _⟩ | ⟨right, _⟩
  · simp [linkEnds, Finset.mem_singleton.mp left]
  · simp [linkEnds, Finset.mem_singleton.mp right]

/-- Entries are in the order of the separately encoded cover listing, then vertex order.
Zero represents an absent mark, and positive values encode a label index plus one. -/
def coverMarksWord (G : Instance) (entries : List (Purchase G × ℚ)) (mark : G.CoverMarks) : Word :=
  entries.flatMap fun entry => (List.ofFn fun v =>
    natWord ((mark entry.1 v).elim 0 (fun e => e.val + 1))).flatten

/-- A block law lists every weight, installed label, mark and component overflow.
The overflow at the component of each vertex is repeated to give a fixed vertex order. -/
def blockSampleWord (G : Instance) (law : ExteriorBlockSample G) : Word :=
  natWord law.count ++ (List.ofFn fun a =>
    ratWord (law.weight a) ++ purchaseWord (law.installed a) ++ shoreWord (G := G) (law.marked a) ++
      (List.ofFn fun v : Fin G.n => natWord
        (law.overflow a (Finset.univ.filter (G.freeConnected Finset.univ v)))).flatten).flatten

/-- Conditions (C1) for the law of one block, including the dyad bounds.
The prescribed mark marginal uses the same cover in every block. -/
def BlockSampleSpec (G : Instance) (x : Point G) (μ : CoverMixture G) (mark : G.CoverMarks)
    (B : Purchase G) (law : ExteriorBlockSample G) : Prop :=
  (∀ a, law.installed a ⊆ B ∧ law.marked a ⊆ G.allFreeLeaves ∧
    ∀ v ∈ law.marked a, ∃ e ∈ law.installed a, v ∈ G.linkEnds e) ∧
  (∀ e ∈ B, law.labelProbability e = x e) ∧
  (∀ v ∈ G.allFreeLeaves, law.markProbability v =
    ∑ J ∈ μ.atoms, if (mark J v).any (fun e => decide (e ∈ B)) then μ.weight J else 0) ∧
  ∀ C ∈ G.components, ∀ I ∈ G.attachmentGroups x C, I ⊆ B →
    law.mean (fun a => (law.overflow a C : ℚ)) = G.mass x I - 2 ∧
    ∀ a, 1 ≤ (I ∩ law.installed a).card ∧ (I ∩ law.installed a).card ≤ 3 + law.overflow a C ∧
      ((G.blockVertices B).card = 2 →
        2 ≤ (I ∩ law.installed a).card ∧ law.overflow a C = (I ∩ law.installed a).card - 2 ∧
        (G.mass x I).floor ≤ ((I ∩ law.installed a).card : ℤ) ∧
        ((I ∩ law.installed a).card : ℤ) ≤ (G.mass x I).ceil)

/-- A dyad has two distinct installed labels. In a larger spanning block
all remaining vertices stay connected after deletion of any quotient vertex. -/
def SpansExteriorBlock (G : Instance) (B installed : Purchase G) : Prop :=
  let vertices := G.blockVertices B
  let edges := installed ∩ B
  (vertices.card = 2 → 2 ≤ edges.card) ∧
  ∀ C ∈ vertices, ∀ S ⊆ vertices.erase C, S.Nonempty → S ≠ vertices.erase C →
    ((edges \ G.cutLinks C) ∩ G.cutLinks (S.biUnion id)).Nonempty

/-- Appendix C ears finish each sampled block within its own budget. -/
def CompletesExteriorBlock (G : Instance) (B installed extra : Purchase G) : Prop :=
  (extra ∩ B).card + 2 ≤ (G.blockVertices B).card ∧ G.SpansExteriorBlock B (installed ∪ extra)

/-- In each anchored leaf-pair component a forest has one root per anchor.
In an anchorless component the selected leaf pairs span a single tree. -/
def ExteriorLeafForest (G : Instance) (x : Point G) (T : Purchase G) : Prop :=
  T ⊆ G.supportedLeafPairs x \ G.external ∧
  ∀ C ∈ G.components, ∀ D ∈ G.leafPairComponents x C,
    let anchors := D.filter fun v => ∃ e ∈ G.cutLinks C, 0 < x e ∧ v ∈ G.linkEnds e
    let edges := T.filter fun e => G.linkEnds e ⊆ D
    edges.card + max 1 anchors.card = D.card ∧
    ∀ U ⊆ D, U.Nonempty → U ≠ D → Disjoint U anchors → (edges ∩ G.cutLinks U).Nonempty

/-- Appendix C repair data for a fixed family of independent block samples.
The protected paths and the leaf forests are chosen before the draw. -/
def ExteriorRepairs (G : Instance) (x : Point G) (θ : ℚ) (laws : G.BlockLaws)
    (P : Purchase G) (ears repair : G.BlockDraw x laws → Purchase G) : Prop :=
  P ⊆ (G.components.biUnion G.noLeafLinks).filter (fun e => 0 < x e) ∧
  (P.card : ℚ) ≤ 28 * G.noLeafMass x / (15 * θ) ∧
  (∀ C ∈ G.components, ∀ U ⊆ C, (G.cutFree U).card = 1 →
    θ ≤ G.mass x (G.cutLinks U ∩ G.noLeafLinks C) → (G.cutLinks U ∩ P).Nonempty) ∧
  (∀ v ∈ G.allFreeLeaves, 0 ≤ G.internalMarkProbability x laws v ∧
    G.internalMarkProbability x laws v ≤ 1) ∧
  (∑ v ∈ G.allFreeLeaves, G.internalMarkProbability x laws v) ≤
    (∑ C ∈ G.components, 2 * G.pairMassIn x C (G.leaves C)) +
      G.anchoredOneMass x + G.anchorlessOneMass x ∧
  (∑ ω, G.drawWeight x laws ω * (G.drawnLabels x laws ω).card) = G.mass x G.external ∧
  (∃ T, G.ExteriorLeafForest x T ∧ ∀ ω, T ⊆ repair ω) ∧
  (∀ ω, ears ω ⊆ G.external.filter (fun e => 0 < x e) ∧ Disjoint (ears ω) (G.drawnLabels x laws ω) ∧
    (∀ B ∈ G.exteriorBlocks x, G.CompletesExteriorBlock B (G.drawnLabels x laws ω) (ears ω)) ∧
    (ears ω).card + 1 + (G.exteriorBlocks x).card ≤ G.components.card ∧
    (∀ e ∈ repair ω, 0 < x e) ∧ G.Augments (P ∪ G.drawnLabels x laws ω ∪ ears ω ∪ repair ω)) ∧
  (∑ ω, G.drawWeight x laws ω * (repair ω).card) ≤
    2 * ((G.exteriorBlocks x).card - (1 : ℚ)) + G.anchorlessCount x +
    (∑ v ∈ G.allFreeLeaves, G.internalMarkProbability x laws v) -
    (1 - θ) * G.countedGroupCount x / 6 +
    (5 / 12) * (∑ C ∈ G.components, ∑ I ∈ G.attachmentGroups x C, (G.mass x I - 2)) +
    G.anchoredOneMass x / 6

/-- An exterior candidate projects one completed draw from the split forest.
Duplicate copies pay for repairs when their projection creates a bridge. -/
def ExteriorCandidate (G : Instance) (x : Point G) (θ : ℚ) (A : Purchase G) : Prop :=
  ∃ (H : Instance) (π : Fin H.n → Fin G.n) (ρ : Fin H.m → Fin G.m), IsolateSplit G H π ρ ∧
    let y := splitPoint G H ρ x
    H.BaseFeasible y ∧ (∀ C ∈ H.components, 2 ≤ C.card) ∧
    ∃ (μ : CoverMixture H) (mark : H.CoverMarks) (laws : H.BlockLaws) (P : Purchase H)
      (ears repair : H.BlockDraw y laws → Purchase H) (ω : H.BlockDraw y laws),
      μ.atoms.card ≤ H.m + 1 ∧ H.MarkedTerminalCover y μ mark ∧
      (∀ B ∈ H.exteriorBlocks y, H.BlockSampleSpec y μ mark B (laws B) ∧
        (laws B).count ≤ H.m + 2 * H.n + 1) ∧
      H.ExteriorRepairs y θ laws P ears repair ∧
      let J := P ∪ H.drawnLabels y laws ω ∪ ears ω ∪ repair ω
      G.RepairsProjection H ρ J A

/-! ## Appendix B. The two routines on a residual cover atom -/

/-- Connectivity and membership in one bridgeless block have the same cut
description, with thresholds one and two respectively. -/
def linkedByCuts (G : Instance) (E : Finset (Edge G)) (d : ℕ) (a b : Fin G.n) : Prop :=
  ∀ U : Shore G, a ∈ U → b ∉ U → d ≤ (G.edgeCut E U).card

/-- The labels used in a processed tree's local spanning forest are its internal
leaf pairs and the exterior labels attaching at one of its leaves. -/
def leafRepairLinks (G : Instance) (x : Point G) (C : Shore G) : Purchase G :=
  (G.supportedLeafPairs x ∩ G.internal C) ∪
    ((G.cutLinks C).filter fun e => 0 < x e ∧ (G.linkEnds e ∩ G.leaves C).Nonempty)

/-- The first Appendix B routine seeds missing groups, completes their quotient
blocks, repairs local leaf cuts, and uses ordinary factor-two rounding on the
remaining bridge cuts. Exceptional single-group trees may defer their seed. -/
def SeedEarRepair (G : Instance) (x : Point G) (untreated : Finset (Shore G))
    (J A : Purchase G) : Prop :=
  ∃ (targets : Finset (Shore G)) (seed : Shore G → Purchase G → Purchase G)
    (ears dropped finish : Purchase G) (localLinks : Shore G → Purchase G),
    targets ⊆ untreated ∧
    (∀ C ∈ targets, (G.attachmentGroups x C).card = 1 ∧ J ∩ G.cutLinks C = ∅ ∧
      G.InternalPerfectMatching x C (J ∩ G.internal C) ∧
      ∀ e ∈ J ∩ G.internal C, ∀ f ∈ J ∩ G.internal C, e ≠ f →
        ¬ G.linkedByCuts (G.installed J) 2 (G.link e).1 (G.link f).1) ∧
    (∀ C ∈ G.components, ∀ I ∈ G.attachmentGroups x C,
      if C ∈ targets ∨ (J ∩ I).Nonempty then seed C I = ∅ else
        let leafPorts := I.filter fun e => (G.linkEnds e ∩ G.leaves C).Nonempty
        (seed C I).card = 1 ∧ seed C I ⊆ I ∧ (leafPorts.Nonempty → seed C I ⊆ leafPorts)) ∧
    let seeds := G.components.biUnion fun C => (G.attachmentGroups x C).biUnion (seed C)
    let initial := (J ∩ G.external) ∪ seeds
    let scaffold := initial ∪ ears
    ears ⊆ (G.external.filter fun e => 0 < x e) \ initial ∧
    (∀ B ∈ G.exteriorBlocks x, G.SpansExteriorBlock B scaffold ∧
      (ears ∩ B).card + 1 ≤ (G.blockVertices B).card + (targets ∩ G.blockVertices B).card) ∧
    dropped ⊆ J ∧ (∀ e ∈ dropped, ∃ C ∈ targets, (G.leaves C).card = 2 ∧
      e ∈ G.internal C ∧ ∀ v ∈ G.leaves C, (G.cutLinks {v} ∩ scaffold).Nonempty) ∧
    (∀ C ∈ G.components, localLinks C ⊆
      if C ∈ untreated then G.supportedLeafPairs x ∩ G.internal C else G.leafRepairLinks x C) ∧
    let base := (J \ dropped) ∪ scaffold ∪ G.components.biUnion localLinks
    G.Connected (G.installed base) ∧
    (∀ (U : Shore G) (f : Fin G.f), G.edgeCut (G.installed base) U = {Sum.inl f} →
      ∀ C ∈ G.components, (G.free f).1 ∈ C → Disjoint (G.cutLinks U) (G.leafRepairLinks x C)) ∧
    let remaining := Finset.univ.filter fun e => 0 < x e ∧
      ∃ U : Shore G, (G.edgeCut (G.installed base) U).card = 1 ∧ e ∈ G.cutLinks U
    finish ⊆ remaining ∧ (finish.card : ℚ) ≤ 2 * G.mass x remaining ∧
    A = base ∪ finish ∧ G.Augments A

def linkComponent (G : Instance) (J : Purchase G) (v : Fin G.n) : Shore G :=
  Finset.univ.filter (G.linkedByCuts (G.installed J) 1 v)

def installedBridges (G : Instance) (J : Purchase G) : Finset (Edge G) :=
  (G.installed J).filter fun e => ∃ U : Shore G, G.edgeCut (G.installed J) U = {e}

/-- Inside the starting component of a bridge-covering trail, shrink the
bridgeless blocks. Shrink each other connected component to a single vertex. -/
def trailCell (G : Instance) (J : Purchase G) (start v : Fin G.n) : Shore G :=
  if v ∈ G.linkComponent J start then Finset.univ.filter (G.linkedByCuts (G.installed J) 2 v)
  else G.linkComponent J v

def bridgeDistance (G : Instance) (J : Purchase G) (a b : Fin G.n) : ℕ :=
  ((G.installedBridges J).filter fun e => ¬ G.linkedByCuts ((G.installed J).erase e) 1 a b).card

end Instance

/-- A trail in the graph of contracted cells. Each node records an original
vertex representing that cell, and each traversed link keeps its input label. -/
structure LeafCoverTrail (G : Instance) where
  length : ℕ
  node : Fin (length + 1) → Fin G.n
  label : Fin length → Fin G.m
  distinct : Function.Injective label

namespace Instance

/-- Excursions alternate with backward selected bridges along the path from the
starting leaf to the endpoint. An outside component is visited at most once. -/
def AlternatingBridgeTrail (G : Instance) (available J : Purchase G)
    (start : Fin G.n) (t : LeafCoverTrail G) : Prop :=
  let cell := G.trailCell J start
  let home := G.linkComponent J start
  let finish := t.node (Fin.last t.length)
  t.node 0 = start ∧ finish ∈ home ∧ cell start ≠ cell finish ∧
  (G.edgeCut (G.installed J) (cell start)).card = 1 ∧
  (∀ i, let a := t.node i.castSucc
    let b := t.node i.succ
    let e := t.label i
    let (u, v) := G.link e
    cell a ≠ cell b ∧
    ((cell a = cell u ∧ cell b = cell v) ∨ (cell a = cell v ∧ cell b = cell u)) ∧
    (if e ∈ J then
      let without := (G.installed J).erase (Sum.inr e)
      a ∈ home ∧ b ∈ home ∧ G.linkedByCuts without 1 start b ∧
        ¬ G.linkedByCuts without 1 start a ∧ ¬ G.linkedByCuts without 1 start finish
     else e ∈ available)) ∧
  (∀ i, i.val = 0 → t.label i ∉ J) ∧
  (∀ i, i.val + 1 = t.length → t.label i ∉ J) ∧
  (∀ i j, i.succ = j.castSucc → t.node i.succ ∈ home → (t.label i ∈ J ↔ t.label j ∉ J)) ∧
  (∀ i j, i < j → t.label i ∈ J → t.label j ∈ J →
    G.bridgeDistance J start (t.node i.succ) < G.bridgeDistance J start (t.node j.succ)) ∧
  ∀ i j, t.node i ∉ home → cell (t.node i) = cell (t.node j) → i = j

/-- Toggle a farthest reachable alternating trail, coalescing its endpoint blocks. -/
def BridgeCoverStep (G : Instance) (available J K : Purchase G) : Prop :=
  ∃ (start : Fin G.n) (t : LeafCoverTrail G), G.AlternatingBridgeTrail available J start t ∧
    (∀ s, G.AlternatingBridgeTrail available J start s →
      G.bridgeDistance J start (s.node (Fin.last s.length)) ≤
        G.bridgeDistance J start (t.node (Fin.last t.length))) ∧
    let toggle := Finset.univ.image t.label
    K = (J \ toggle) ∪ (toggle \ J) ∧
    (G.installedBridges K).card < (G.installedBridges J).card ∧
    G.linkedByCuts (G.installed K) 2 start (t.node (Fin.last t.length)) ∧
    ∀ a b, G.linkedByCuts (G.installed J) 2 a b → G.linkedByCuts (G.installed K) 2 a b

/-- A gluing step merges bridgeless components. Ordinary gluing purchases a
cycle in the component quotient. In a small-cycle swap the removed labels
belong to one cycle with at most two paid links. -/
def CycleGlueStep (G : Instance) (x : Point G) (J K : Purchase G) : Prop :=
  let parts := Finset.univ.image (G.linkComponent J)
  let added := K \ J
  let removed := J \ K
  let merged := parts.filter fun C => (G.cutLinks C ∩ added).Nonempty
  G.installedBridges J = ∅ ∧ G.installedBridges K = ∅ ∧ 2 ≤ merged.card ∧
  (∀ e ∈ added, 0 < x e) ∧
  (∀ C ∈ merged, ∀ D ∈ merged, ∀ a ∈ C, ∀ b ∈ D, G.linkedByCuts (G.installed K) 1 a b) ∧
  (if removed = ∅ then
    added.card = merged.card ∧ (∀ C ∈ merged, (G.cutLinks C ∩ added).card = 2)
   else
    ∃ C ∈ merged, removed ⊆ J ∩ G.internal C ∧ (J ∩ G.internal C).card ≤ 2 ∧
      (∀ v ∈ C, (G.edgeCut (G.installed J) {v}).card = 2) ∧
      added.card + 1 = removed.card + merged.card)

/-- The second Appendix B routine takes one pair per nonsingleton star of
the minimal leaf cover and applies Appendix A bridge covering and gluing. -/
def MatchingCoverRepair (G : Instance) (x : Point G) (J A : Purchase G) : Prop :=
  let support := Finset.univ.filter fun e => 0 < x e
  ∃ M available K : Purchase G, M ⊆ J ∧ G.LeafMatching x M ∧
    M.card + J.card = G.allFreeLeaves.card ∧
    (available = support ∨ ∃ E ⊆ support, Disjoint E (G.supportedLeafPairs x) ∧
      available = G.supportedLeafPairs x ∪ E ∧ G.Augments available ∧
      G.nonleafIncidence (G.incidence E) Finset.univ ≤ 2 * G.nonleafIncidence x Finset.univ) ∧
    Relation.ReflTransGen (G.BridgeCoverStep available) M K ∧ G.installedBridges K = ∅ ∧
    Relation.ReflTransGen (G.CycleGlueStep x) K A ∧ G.Augments A

/-! ## Candidate constructions -/

/-- A tree on exactly the specified vertices, using the given paid labels. -/
def LinkTree (G : Instance) (D : Shore G) (J : Purchase G) : Prop :=
  J ⊆ G.internal D ∧ J.card + 1 = D.card ∧
    ∀ S ⊆ D, S.Nonempty → S ≠ D → (J ∩ G.cutLinks S).Nonempty

/-- Appendix B chooses supported spanning trees in each processed tree. The
nondisplayed bipartition case buys a separate tree on each of its two sides. -/
def LeafPreprocessing (G : Instance) (x : Point G) (J : Purchase G) : Prop :=
  J ⊆ G.supportedLeafPairs x \ G.external ∧
  ∀ C ∈ G.components,
    let L := G.leaves C
    let K := J ∩ G.internal C
    if C ∈ G.untreatedTrees x then K = ∅
    else if ¬ G.leafPairConnected x L then
      ∀ D ∈ G.leafPairComponents x C, G.LinkTree D (K ∩ G.internal D)
    else if Even L.card ∧ ¬ G.DisplaysLeafBipartitions x C then
      ∃ S ⊆ L, G.leafPairConnected x S ∧ G.leafPairConnected x (L \ S) ∧
        (¬ ∃ U ⊆ C, U ∩ L = S ∧ (G.cutFree U).card = 1) ∧
        K = (K ∩ G.internal S) ∪ (K ∩ G.internal (L \ S)) ∧
        G.LinkTree S (K ∩ G.internal S) ∧ G.LinkTree (L \ S) (K ∩ G.internal (L \ S))
    else G.LinkTree L K

/-- The two Appendix B routines share the same preprocessing, split residual
forest and dominated cover decomposition. Each tries all atoms. The resulting
original purchases retain the prepaid links and lift the repaired projection. -/
def LeafCandidates (G : Instance) (x : Point G) (A₁ A₂ : Purchase G) : Prop :=
  ∃ (pre : Purchase G) (H : Instance) (π : Fin G.n → Fin H.n)
    (κ : Fin H.f → Fin G.f) (ι : Fin H.m → Fin G.m),
    G.LeafPreprocessing x pre ∧ FreeContraction G H π κ ι ∧
    (∀ a b, π a = π b ↔ G.freeConnected (G.protectedByPairs pre) a b) ∧
    ∃ (S : Instance) (σ : Fin S.n → Fin H.n) (ρ : Fin S.m → Fin H.m),
      IsolateSplit H S σ ρ ∧
      let y := splitPoint H S ρ (fun i => x (ι i))
      let untreated := (G.untreatedTrees x).image fun C =>
        Finset.univ.filter fun v : Fin S.n => σ v ∈ C.image π
      ∃ (μ : CoverMixture S) (first second : Purchase S → Purchase G),
        μ.atoms.card ≤ S.m + 1 ∧ (∀ e, μ.marginal e ≤ y e) ∧
        (∀ J ∈ μ.atoms, 0 < μ.weight J ∧ S.MinimalTerminalCover J ∧
          ∃ (U V : Purchase S) (P Q : Purchase H),
            S.SeedEarRepair y untreated J U ∧ S.MatchingCoverRepair y J V ∧
            H.RepairsProjection S ρ U P ∧ H.RepairsProjection S ρ V Q ∧
            first J = pre ∪ P.image ι ∧ second J = pre ∪ Q.image ι) ∧
        A₁ ∈ μ.atoms.image first ∧ A₂ ∈ μ.atoms.image second ∧
        ∀ J ∈ μ.atoms, A₁.card ≤ (first J).card ∧ A₂.card ≤ (second J).card

/-- Section 7 buys a spanning tree of each low-mass anchorless component and
rounds the guide remaining after the protected paths have been contracted. -/
def AnchorlessCandidate (G : Instance) (x : Point G) (A : Purchase G) : Prop :=
  let chosen := G.components.biUnion fun C =>
    (G.anchorlessComponents x C).filter fun D => G.oneLeafMass x C D < 1
  ∃ P R : Purchase G,
    P ⊆ G.supportedLeafPairs x ∧ (∀ e ∈ P, ∃ D ∈ chosen, e ∈ G.internal D) ∧
    (∀ D ∈ chosen, G.LinkTree D (P ∩ G.internal D)) ∧
    (∀ e ∈ R, 0 < x e ∧ e ∉ G.eliminatedLinks P) ∧
    (R.card : ℚ) ≤ 2 * (G.cost x - G.mass x (G.eliminatedLinks P)) ∧
    A = P ∪ R ∧ G.Augments A

/-- The branch candidate buys the distinct labels of the chosen outward arcs. -/
def BranchingCandidate (G : Instance) (x : Point G) (A : Purchase G) : Prop :=
  ∃ (r : Fin G.n) (T₁ T₂ : Finset (Arc G)), (G.cutFree {r}).card ≤ 1 ∧
    G.OutArborescence r T₁ ∧ G.OutArborescence r T₂ ∧ Disjoint T₁ T₂ ∧
    A = G.projectArcs (T₁ ∪ T₂) ∧ (∀ e ∈ A, 0 < x e) ∧
    ((G.paidArcs (T₁ ∪ T₂)).card : ℚ) ≤ 2 * G.cost x - G.mass x (G.cutLinks {r})

end Instance

/-- The leaf routines use the same preprocessing and cover decomposition in
`LeafCandidates`. The concentration machine also accepts the chosen trees. -/
structure CandidateRoutines where
  tree : PolyMachine
  branch : PolyMachine
  seedEar : PolyMachine
  matching : PolyMachine
  exterior : PolyMachine
  anchorless : PolyMachine
  concentration : PolyMachine

/-- The machines are fixed across instances. The batch lists their respective
outputs on the same guide, and rounding returns its first cheapest entry. -/
def CandidateComparison (generate round : PolyMachine) : Prop :=
  ∃ routines : CandidateRoutines, ConcentratesOnTrees routines.concentration ∧
    ∀ (G : Instance) (x : Point G), G.HalfFeasible x →
      let k := G.components.card
      let z := G.cost x
      let saving := fun A : Purchase G => 2 * z - A.card
      let input := graphWord G ++ pointWord x
      ∃ (batch : List (Purchase G)) (A tree Q : Purchase G),
        generate.computes input (purchaseListWord batch) ∧
        round.computes input (purchaseWord A) ∧
        cheapest batch = some A ∧ (∀ C ∈ batch, G.Augments C) ∧
        routines.tree.computes input (purchaseWord tree) ∧
        G.CompletesTree Q ∧ (∀ e ∈ Q, 0 < x e) ∧ Q ⊆ tree ∧
        (∀ e ∈ tree, 0 < x e) ∧ G.Augments tree ∧
        (tree.card : ℚ) ≤ Q.card + (7 / 4 : ℚ) * (z - G.mass x Q) ∧
        (k = 1 → batch = [tree]) ∧
        (k = 2 → ∃ branch, batch = [tree, branch] ∧
          routines.branch.computes input (purchaseWord branch) ∧
          G.BranchingCandidate x branch ∧ 1 ≤ saving branch) ∧
        (3 ≤ k → ∃ leaf₁ leaf₂ ext anc conc,
          let θ : ℚ := 225 / 241
          let H := G.components.filter fun C => (G.anchorlessComponents x C).Nonempty
          batch = [tree, leaf₁, leaf₂, ext, anc, conc] ∧
          routines.seedEar.computes input (purchaseWord leaf₁) ∧
          routines.matching.computes input (purchaseWord leaf₂) ∧
          G.LeafCandidates x leaf₁ leaf₂ ∧
          routines.exterior.computes (input ++ ratWord θ) (purchaseWord ext) ∧
          G.ExteriorCandidate x θ ext ∧
          routines.anchorless.computes input (purchaseWord anc) ∧ G.AnchorlessCandidate x anc ∧
          routines.concentration.computes (input ++ shoreWord (G := G) (H.biUnion id))
            (purchaseWord conc) ∧ G.ConcentrationCandidate x H conc ∧
          let d := G.leafExteriorExcess x
          let u := G.leafInternalNonleafMass x
          let s₀ := G.untreatedSurplus x
          s₀ / 4 - 11 * d - 17 * u ≤ saving leaf₁ ∧
          (k : ℚ) / 24 - 41 * s₀ / 24 - 8 * d - 11 * u ≤ saving leaf₂ ∧
          2 + (2 / 3375) * G.noLeafMass x + (5 / 6) * G.anchoredOneMass x +
            (G.anchorlessOneMass x - G.anchorlessCount x) + G.blockExcess x / 6 +
            (16 / 241) * G.countedGroupCount x / 6 ≤ saving ext ∧
          (∑ C ∈ G.components, ∑ D ∈ G.anchorlessComponents x C,
            max 0 (1 - G.oneLeafMass x C D)) ≤ saving anc ∧
          (∑ C ∈ H, (G.mass x (G.internal C) / 4 - 11 * G.mass x (G.cutLinks C) / 4 +
            (G.attachmentGroups x C).card)) ≤ saving conc)

end

end BoundedWeights.ExactLP
