module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

/-! Labelled multigraphs, binary algorithm interfaces and the relaxation in
weighted-2ecss-paper.tex. A label is a physical edge, even in a parallel bank.
The guide lives on all labels, including installed edges. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
open Classical
attribute [local instance] propDecidable
set_option autoImplicit false
namespace WeightedECSS

structure Graph where
  n : ℕ
  m : ℕ
  ends : Fin m → Fin n × Fin n
  c : Fin m → ℚ
  nonneg : ∀ e, 0 ≤ c e

abbrev V (G : Graph) := Fin G.n
abbrev E (G : Graph) := Fin G.m
abbrev Edges (G : Graph) := Finset (E G)
abbrev Shore (G : Graph) := Finset (V G)
abbrev Point (G : Graph) := E G → ℝ
abbrev Guide (G : Graph) := E G → ℚ
def realPoint {G : Graph} (x : Guide G) : Point G := fun e => x e

/-! ## Algorithms and finite distributions

The vertex count is unary. Naturals otherwise have self-delimiting binary
encodings, and each set of labels or vertices has a fixed-length bit mask.
An explicit distribution in a polynomial-time output has polynomial support. -/
abbrev Word := List Bool
def natWord (n : ℕ) : Word :=
  let bits := Computability.encodeNat n
  List.replicate bits.length true ++ [false] ++ bits
def ratWord (q : ℚ) : Word := [decide (q < 0)] ++ natWord q.num.natAbs ++ natWord q.den
def setWord {n : ℕ} (S : Finset (Fin n)) : Word := List.ofFn (fun i => decide (i ∈ S))
def graphWord (G : Graph) : Word :=
  List.replicate G.n true ++ [false] ++ natWord G.m ++
  (List.ofFn fun e => natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ ratWord (G.c e)).flatten
def guideWord {G : Graph} (x : Guide G) : Word := (List.ofFn fun e => ratWord (x e)).flatten

structure Machine extends Turing.TM2ComputableAux Bool Bool where
  finiteAlphabet : ∀ k, Finite (tm.Γ k)
  bound : Polynomial ℕ
def Machine.runs (M : Machine) (input output : Word) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (input.map M.inputAlphabet.symm)
    (some (output.map M.outputAlphabet.symm)) (M.bound.eval input.length))

def listWord {α : Type} (enc : α → Word) (xs : List α) : Word :=
  natWord xs.length ++ xs.flatMap enc
def familyWord {n : ℕ} (U : Finset (Finset (Fin n))) : Word :=
  listWord id ((U.val.map setWord).sort (· ≤ ·))
abbrev Arc (G : Graph) := E G × Bool
abbrev Arcs (G : Graph) := Finset (Arc G)
abbrev Mix (α : Type) := List (α × ℚ)
def distribution {α : Type} (w : Mix α) := (∀ a ∈ w, 0 ≤ a.2) ∧ (w.map Prod.snd).sum = 1
def mean {α : Type} (w : Mix α) (f : α → ℝ) : ℝ := (w.map fun a => (a.2 : ℝ) * f a.1).sum
def mixWord {α : Type} (enc : α → Word) (w : Mix α) : Word :=
  listWord (fun a => enc a.1 ++ ratWord a.2) w

/-! ## Constants and parameters

The powers in eq:constants are kept symbolic. The paper takes s = ρ, so
both thresholds use `rho`. In eq:params, `mSteps h` is the least j with
2^j ≥ 250/h³ for positive h. -/
def qGrid : ℚ := 1 + 1/10^40
def largeL : ℕ := 10^30
def periodB : ℕ := 10^170
def growthA : ℕ := (1 + 4*largeL)^periodB
def tinyT : ℚ := 1 / (10^50 * (growthA : ℚ))
def rho : ℚ := tinyT / (10^55 * (growthA : ℚ))
def beta : ℚ := 1/10^14
def gain : ℚ := 1/10^35
def cStar : ℚ := 10^75 / rho
def kappa : ℚ := rho / 10^112
def mSteps (h : ℚ) : ℕ := Nat.clog 2 ⌈250 / h^3⌉₊
def theta (h : ℚ) : ℚ := h / (10 * mSteps h)
def smallA (h : ℚ) : ℚ := h^3 / (10^5 * (mSteps h : ℚ)^2)
def nu (h : ℚ) : ℚ := smallA h / 100
def alpha (h : ℚ) : ℚ := smallA h / 8
def epsilon (h : ℚ) : ℚ := h^6 / (10^12 * (mSteps h : ℚ)^4)
def thinness (h : ℚ) : ℕ := ⌈1 / alpha h⌉₊

namespace Graph
variable (G : Graph)

/-! ## Cuts, purchases and ordinary guides -/

def free : Edges G := univ.filter fun e => G.c e = 0
def links : Edges G := univ \ G.free
def price (A : Edges G) : ℚ := ∑ e ∈ A, G.c e
def spend (x : Point G) (A : Edges G) : ℝ := ∑ e ∈ A, (G.c e : ℝ) * x e
def z (x : Point G) := G.spend x univ
def cut (A : Edges G) (S : Shore G) := A.filter fun e => ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)
def proper (S : Shore G) := S.Nonempty ∧ S ≠ univ
def separates (S : Shore G) (u v : V G) := u ∈ S ∧ v ∉ S
def joined (A : Edges G) (u v : V G) := ∀ S, G.separates S u v → (G.cut A S).Nonempty
def robust (A : Edges G) (u v : V G) := ∀ S, G.separates S u v → 2 ≤ (G.cut A S).card
def feasible (A : Edges G) := ∀ S, G.proper S → 2 ≤ (G.cut A S).card
def opt : ℝ := sInf {v | ∃ H, G.feasible H ∧ v = (G.price H : ℝ)}
def bridge (A : Edges G) (e : E G) := e ∈ A ∧ ¬ G.joined (A.erase e) (G.ends e).1 (G.ends e).2
def forest (A : Edges G) := ∀ e ∈ A, G.bridge A e
def tree (T : Edges G) := G.forest T ∧ ∀ u v, G.joined T u v
def degree (A : Edges G) (v : V G) := (G.cut A {v}).card
def paths (A : Edges G) := G.forest A ∧ ∀ v, G.degree A v ≤ 2
def component (A : Edges G) (v : V G) : Shore G := univ.filter (G.joined A v)
def components (A : Edges G) := univ.image (G.component A)
def k := (G.components G.free).card
def incidence (A : Edges G) : Point G := fun e => if e ∈ A then 1 else 0
def internal (A : Edges G) (S : Shore G) := A.filter fun e => (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S
def mass (x : Point G) (A : Edges G) : ℝ := ∑ e ∈ A, x e
def cost (d : Guide G) (A : Edges G) : ℚ := ∑ e ∈ A, d e
def dot (d : Guide G) (x : Point G) : ℝ := ∑ e, (d e : ℝ) * x e
def mst (d : Guide G) : ℝ := sInf {v | ∃ T, G.tree T ∧ v = (G.cost d T : ℝ)}
def admissible (d : Guide G) := (∀ e ∈ G.free, d e = 0) ∧
  ∀ e ∈ G.links, G.c e ≤ d e ∧ ∃ f, d e = G.c f
def normal := G.forest G.free ∧ ∀ e, (G.ends e).1 ≠ (G.ends e).2
def integral (A : Edges G) := G.feasible A ∧ G.free ⊆ A
def boxed (x : Point G) := (∀ e, x e ∈ Set.Icc (0:ℝ) 1) ∧
  ∀ S, G.proper S → 2 ≤ G.mass x (G.cut univ S)
def ordinary (x : Point G) := G.boxed x ∧ ∀ e ∈ G.free, x e = 1
def z₀ : ℝ := sInf {v | ∃ x, G.ordinary x ∧ v = G.z x}
def context (x : Point G) := 2 ≤ G.n ∧ G.normal ∧ G.feasible univ ∧ G.ordinary x ∧ 0 < G.z x

/-- No rescaling or pruning of parallel labels. Preserve their original order
and index free blocks by the order of their first vertices. -/
structure Reduction (G N : Graph) where
  vertex : V G → V N
  edge : E N → E G
def Reduction.valid {N : Graph} (R : Reduction G N) :=
  Function.Surjective R.vertex ∧ StrictMono R.edge ∧
  (∀ u v, R.vertex u = R.vertex v ↔ G.robust G.free u v) ∧
  (∀ u v, R.vertex u < R.vertex v → ∃ w < v, R.vertex w = R.vertex u) ∧
  (∀ e, N.ends e = (R.vertex (G.ends (R.edge e)).1, R.vertex (G.ends (R.edge e)).2) ∧
    (N.ends e).1 ≠ (N.ends e).2 ∧ N.c e = G.c (R.edge e)) ∧
  ∀ e, R.vertex (G.ends e).1 ≠ R.vertex (G.ends e).2 → e ∈ univ.image R.edge
def Reduction.liftEdges {N : Graph} (R : Reduction G N) (A : Edges N) := G.free ∪ A.image R.edge
def Reduction.word {N : Graph} (R : Reduction G N) : Word :=
  graphWord N ++ (List.ofFn fun v => natWord (R.vertex v).val).flatten ++
    (List.ofFn fun e => natWord (R.edge e).val).flatten

/-! ## Thin-set prices and packings -/

/-- Edge membership in the unique forest path from u to v. -/
def path (T : Edges G) (u v : V G) : Edges G :=
  T.filter fun f => G.joined T u v ∧ ¬ G.joined (T.erase f) u v
def route (T : Edges G) (e : E G) := G.path T (G.ends e).1 (G.ends e).2
def onPath (T P : Edges G) (v : V G) := P.Nonempty ∧ ∃ u w, P = G.path T u w ∧
  (v = u ∨ v = w ∨ ∃ e ∈ P, (G.ends e).1 = v ∨ (G.ends e).2 = v)

/-- Paths are shadow identities. A minimum-price underlying label realizes each one. -/
def providers (T P : Edges G) : Edges G := (G.links \ T).filter fun e => P ⊆ G.route T e
def shadow (T P : Edges G) := P.Nonempty ∧ (∃ u v, P = G.path T u v) ∧ (G.providers T P).Nonempty
def shadowPrice (T P : Edges G) : ℚ :=
  if h : (G.providers T P).Nonempty then ((G.providers T P).image G.c).min' (h.image _) else 0
def familyPrice (T : Edges G) (U : Finset (Edges G)) := ∑ P ∈ U, G.shadowPrice T P
def reference (T : Edges G) (r : V G) (U : Finset (Edges G)) :=
  U.Nonempty ∧ (∀ P ∈ U, G.shadow T P ∧ ∃ u v, P = G.path T u v ∧ P ⊆ G.path T r v) ∧
  ∀ P ∈ U, ∀ Q ∈ U, P ≠ Q → Disjoint P Q
def thin (T : Edges G) (b : ℕ) (C : Finset (Edges G)) :=
  (∀ P ∈ C, G.shadow T P) ∧ ∀ v, (C.filter fun P => G.onPath T P v).card ≤ b
def drop (U C : Finset (Edges G)) := U.filter (· ⊆ C.biUnion id)
def ratio (T : Edges G) (U C : Finset (Edges G)) :=
  G.familyPrice T C / G.familyPrice T (G.drop U C)
def eligible (T : Edges G) (b : ℕ) (U C : Finset (Edges G)) :=
  G.thin T b C ∧ 0 < G.familyPrice T (G.drop U C)
def h (T : Edges G) (b : ℕ) (U : Finset (Edges G)) : ℚ :=
  let values := ((univ : Finset (Finset (Edges G))).filter (G.eligible T b U)).image (G.ratio T U)
  if hv : values.Nonempty then values.min' hv else 0
def treeFor (T : Edges G) := G.tree T ∧ G.free ⊆ T
def thinRow (tol : ℚ) (x : Point G) (T : Edges G) (U : Finset (Edges G)) :=
  ((1-alpha tol) * G.familyPrice T U * G.h T (thinness tol) U : ℚ) ≤ G.z x
def thinFeasible (tol : ℚ) (x : Point G) :=
  ∀ T, G.treeFor T → ∀ r U, G.reference T r U → G.thinRow tol x T U
def thinViolation (tol : ℚ) (x : Point G) (w : Word) :=
  ∃ T r U, G.treeFor T ∧ G.reference T r U ∧ ¬ G.thinRow tol x T U ∧
    w = setWord T ++ natWord r.val ++ familyWord U

/- A packing is an arc set. Its two possible directions have distinct indices. -/
def arcEnds (a : Arc G) : V G × V G := if a.2 then (G.ends a.1).swap else G.ends a.1
def outTree (r : V G) (A : Arcs G) := A.card = G.n - 1 ∧
  ∀ S : Shore G, S.Nonempty → r ∉ S → ∃ a ∈ A, (G.arcEnds a).1 ∉ S ∧ (G.arcEnds a).2 ∈ S
def arcsWord (A : Arcs G) := setWord ((univ : Edges G).filter fun e => (e,false) ∈ A) ++
  setWord ((univ : Edges G).filter fun e => (e,true) ∈ A)
def packing (r : V G) (D : Arcs G) :=
  ∃ A B, G.outTree r A ∧ G.outTree r B ∧ Disjoint A B ∧ D = A ∪ B
def proj (D : Arcs G) : Edges G := D.image Prod.fst
def arcPrice (D : Arcs G) : ℝ := ∑ a ∈ D, (G.c a.1 : ℝ)
def dominated (x : Point G) (r : V G) (w : Mix (Arcs G)) := distribution w ∧
  (∀ d ∈ w, G.packing r d.1) ∧ ∀ a : Arc G,
    mean w (fun D => if a ∈ D then 1 else 0) ≤ x a.1
def insideArcs (S : Shore G) : Arcs G := univ.filter fun a =>
  (G.arcEnds a).1 ∈ S ∧ (G.arcEnds a).2 ∈ S
def heads (v : V G) : Arcs G := univ.filter fun a => (G.arcEnds a).2 = v
def arcForest (D : Arcs G) :=
  ∀ S : Shore G, S.Nonempty → (D ∩ G.insideArcs S).card ≤ S.card - 1
def twoForests (D : Arcs G) :=
  ∃ A B, G.arcForest A ∧ G.arcForest B ∧ Disjoint A B ∧ D = A ∪ B
def headIndependent (r : V G) (D : Arcs G) :=
  ∀ v, (D ∩ G.heads v).card ≤ if v = r then 0 else 2
def baseOf (I : Arcs G → Prop) (D : Arcs G) := I D ∧ ∀ F, I F → D ⊆ F → D = F
def packingHull (r : V G) (y : Arc G → ℝ) :=
  ∃ p : Arcs G → ℝ, (∀ D, 0 ≤ p D) ∧ (∑ D, p D) = 1 ∧
    (∀ D, p D ≠ 0 → G.packing r D) ∧ ∀ a, y a = ∑ D, if a ∈ D then p D else 0

/-! ## Terminal blocks and histories

Lists allow repeated terms. Penalties are evaluated on the comparison
vector with the recorded cuts held fixed. -/
structure Penalty (G : Graph) where
  coords : List (E G)
  cuts : List (Shore G)
def evalPenalty (P : Penalty G) (x : Point G) : ℝ :=
  (P.coords.map x).sum + (P.cuts.map fun S => G.mass x (G.cut univ S) - 2).sum
structure Terminal (G : Graph) where
  blocks : Finset (Shore G)
  labels : Edges G
  demand : Shore G → ℕ
  penalty : Shore G → Penalty G
def terminalOK (T : Terminal G) :=
  (∀ v ∈ T.blocks, v.Nonempty ∧ (T.demand v = 1 ∨ T.demand v = 2) ∧
    ∀ S ∈ (T.penalty v).cuts, G.proper S) ∧
  (∀ v ∈ T.blocks, ∀ w ∈ T.blocks, v ≠ w → Disjoint v w) ∧
  ∀ e ∈ T.labels, ∃ v ∈ T.blocks, ∃ w ∈ T.blocks, v ≠ w ∧
    (G.ends e).1 ∈ v ∧ (G.ends e).2 ∈ w
def demandSlack (T : Terminal G) (v : Shore G) (x : Point G) : ℝ :=
  G.mass x (G.cut T.labels v) + G.evalPenalty (T.penalty v) x - T.demand v
def demandHolds (T : Terminal G) (v : Shore G) (x : Point G) := 0 ≤ G.demandSlack T v x
def rowIndex (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) :=
  U ⊆ T.blocks ∧ J ⊆ G.cut T.labels (U.biUnion id) ∧ Odd ((∑ v ∈ U, T.demand v) + J.card)
def terminalLhs (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) (x : Point G) :=
  G.mass x (G.internal T.labels (U.biUnion id)) +
    G.mass x (G.cut T.labels (U.biUnion id) \ J) + ∑ v ∈ U, G.evalPenalty (T.penalty v) x
def terminalRow (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) (x : Point G) :=
  ((∑ v ∈ U, (T.demand v : ℝ)) - J.card + 1)/2 ≤ G.terminalLhs T U J x
def terminalWord (T : Terminal G) : Word :=
  setWord T.labels ++ listWord id ((T.blocks.val.map fun v =>
    setWord v ++ natWord (T.demand v) ++ listWord (fun i => natWord i.val) (T.penalty v).coords ++
    listWord setWord (T.penalty v).cuts).sort (· ≤ ·))
def oddViolation (T : Terminal G) (x : Point G) (w : Word) :=
  ∃ U J, G.rowIndex T U J ∧ ¬ G.terminalRow T U J x ∧
    w = G.terminalWord T ++ familyWord U ++ setWord J
def violates (T : Terminal G) (x : Point G) (w : Word) :=
  (∃ v ∈ T.blocks, ¬ G.demandHolds T v x ∧ w = false :: (G.terminalWord T ++ setWord v)) ∨
  ∃ u, w = true :: u ∧ G.oddViolation T x u

inductive OrdinaryRow (G : Graph) where
  | lower (e : E G)
  | upper (e : E G)
  | installed (e : E G)
  | cut (S : Shore G)
def allowed : OrdinaryRow G → Prop
  | .cut S => G.proper S
  | .installed e => e ∈ G.free
  | _ => True
def rowSlack (x : Point G) : OrdinaryRow G → ℝ
  | .lower e => x e
  | .upper e => 1 - x e
  | .installed e => x e - 1
  | .cut S => G.mass x (G.cut univ S) - 2
/-- Each occurrence contributes 1/k times an ordinary row. Equality on
all real vectors specifies both the coefficients and the constant term. -/
def generated (k : ℕ) (f : Point G → ℝ) :=
  ∃ rows : List (OrdinaryRow G), (∀ r ∈ rows, G.allowed r) ∧
    ∀ x, (k : ℝ) * f x = (rows.map (G.rowSlack x)).sum
def certified (T : Terminal G) := ∀ v ∈ T.blocks, G.generated 2 (G.demandSlack T v)
/-- Before rounding the odd numerator, the slack is larger by one half. -/
def quarter (T : Terminal G) (U : Finset (Shore G)) (J : Edges G) :=
  G.generated 4 fun x => G.terminalLhs T U J x - ((∑ v ∈ U, (T.demand v : ℝ)) - J.card)/2

/-! ## Exchanges and interval scans -/

/-- The tree uses the projected labels of the arc set alone. -/
def packingMST (D : Arcs G) : ℝ :=
  sInf {v | ∃ T ⊆ G.proj D, G.tree T ∧ v = (G.price T : ℝ)}
def cheapArcs (D : Arcs G) (w : ℝ) := D.filter fun e => (G.c e.1 : ℝ) ≤ w
def graphicRank (D : Arcs G) := G.n - (G.components (G.proj D)).card
def defect (D : Arcs G) (w : ℝ) : ℝ :=
  let A := G.cheapArcs D w
  2 * (G.graphicRank A : ℝ) - A.card

/-- All integrands in the exchange argument are constant between distinct
input prices, take their right-hand value at a breakpoint, and vanish from
the largest price onwards. Integrate exactly by summing those rectangles. -/
def priceSteps : Finset ℝ := univ.image fun e => (G.c e : ℝ)
def prevPrice (lo w : ℝ) : ℝ :=
  sSup {v | v = lo ∨ (v ∈ G.priceSteps ∧ v < w)}
def priceIntegral (f : ℝ → ℝ) : ℝ :=
  ∑ w ∈ G.priceSteps, let v := G.prevPrice 0 w; (w - v) * f v
def priceLength (lo hi : ℝ) (P : ℝ → Prop) : ℝ :=
  ∑ w ∈ (insert hi G.priceSteps).filter (fun w => lo < w ∧ w ≤ hi),
    let v := G.prevPrice lo w
    if P v then w - v else 0

/-- Two distinct vertices are neighbors precisely when some linear functional
exposes just those two packings. There are no marginal constraints here. -/
def neighbor (r : V G) (D N : Arcs G) :=
  G.packing r D ∧ G.packing r N ∧ D ≠ N ∧ ∃ f : Arc G → ℝ,
    (∑ a ∈ D, f a) = (∑ a ∈ N, f a) ∧
    ∀ A, G.packing r A → A ≠ D → A ≠ N → (∑ a ∈ A, f a) < ∑ a ∈ D, f a

def arcIndicator (A : Arcs G) (e : Arc G) : ℝ := if e ∈ A then 1 else 0
/-- The weights in a move list need not sum to one. -/
def moveList (r : V G) (D Y : Arcs G) (l : Mix (Arcs G)) :=
  (∀ a ∈ l, G.neighbor r D a.1 ∧ 0 ≤ a.2) ∧
  (∀ e, G.arcIndicator Y e - G.arcIndicator D e =
    mean l (fun N => G.arcIndicator N e - G.arcIndicator D e)) ∧
  (l.map Prod.snd).sum ≤ ((Y \ D).card : ℚ)
def potential (h : ℚ) (D : Arcs G) : ℝ := G.arcPrice D + nu h * G.packingMST D
def tolerance (h : ℚ) (x : Point G) : ℝ := epsilon h * G.z x / (2 * G.n)
def mstGain (D Y : Arcs G) : ℝ := G.packingMST D - G.packingMST (D ∪ Y)
def mstLoss (D Y : Arcs G) : ℝ := G.packingMST Y - G.packingMST (D ∪ Y)

/-- Invariants after the initial minimum-cost test and the local stopping
test, in the case where (terminalD) holds. Only the listed moves are tested. -/
def atStop (h : ℚ) (x : Point G) (r : V G) (w : Mix (Arcs G)) (D : Arcs G) :=
  0 < h ∧ h ≤ 1/100 ∧ G.context x ∧ G.dominated x r w ∧ G.packing r D ∧
  (∀ Y, G.packing r Y → (2 - (epsilon h : ℝ)) * G.z x < G.arcPrice Y) ∧
  (∀ a ∈ w, ∃ l, G.moveList r D a.1 l ∧
    ∀ b ∈ l, G.potential h D ≤ G.potential h b.1 + G.tolerance h x) ∧
  (1 - (smallA h : ℝ)) * G.z x < G.packingMST D ∧ G.packingMST D ≤ 101/100 * G.z x ∧
  G.arcPrice D ≤ (2 + (epsilon h : ℝ)) * G.z x ∧
  G.arcPrice D - 2*G.packingMST D ≤ 3*(smallA h : ℝ)*G.z x

def priceParts (D : Arcs G) (t : ℝ) := G.components (G.proj (G.cheapArcs D t))
def touched (D Y : Arcs G) (t : ℝ) :=
  (G.priceParts D t).filter fun S => (G.cut (G.proj (G.cheapArcs Y t)) S).Nonempty
def badParts (D : Arcs G) (w : Mix (Arcs G)) (γ t : ℝ) :=
  (G.priceParts D t).filter fun S => γ < mean w (fun Y => if S ∈ G.touched D Y t then 1 else 0)

/-- Each pass starts empty. A tied upper endpoint may be processed in any order. -/
def scan (D : Arcs G) (A : Edges G) (U : E G → ℝ) (R : Edges G) :=
  (∀ e ∈ A, 0 < G.c e ∧ (G.c e : ℝ) ≤ U e) ∧
  ∃ order : List (E G), order.Nodup ∧ order.toFinset = A ∧
    order.Pairwise (fun e f => U e ≤ U f) ∧
    R = order.foldl (fun S e =>
      if G.joined (G.proj (G.cheapArcs D (U e)) ∪ S) (G.ends e).1 (G.ends e).2
      then S else insert e S) (∅ : Edges G)
def active (U : E G → ℝ) (R : Edges G) (t : ℝ) :=
  R.filter fun e => (G.c e : ℝ) ≤ t ∧ t ≤ U e

def stepRatio (h : ℚ) (j : ℕ) : ℝ := 2^j * (h : ℝ)
def scanUpper (h : ℚ) (j : ℕ) (e : E G) : ℝ := (1 + stepRatio h j) * G.c e
def scanLabels (h : ℚ) (D : Arcs G) (w : Mix (Arcs G)) (j : ℕ) :=
  if j = mSteps h then G.links else
  let s := stepRatio h j
  G.links.filter fun e =>
    s * G.c e / 2 ≤ G.priceLength (G.c e) (G.scanUpper h j e) (fun t =>
      let bad := G.badParts D w (theta h / s) t
      ∃ S ∈ bad, ∃ T ∈ bad, S ≠ T ∧ (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ T)
def allScans (h : ℚ) (D : Arcs G) (w : Mix (Arcs G)) (R : ℕ → Edges G) :=
  ∀ j ≤ mSteps h, G.scan D (G.scanLabels h D w j) (G.scanUpper h j) (R j)
def extraLabels (h : ℚ) (R : ℕ → Edges G) :=
  G.free ∪ (range (mSteps h + 1)).biUnion R
def bottleneck (T : Edges G) (e : E G) : ℚ :=
  let prices := insert 0 ((G.route T e).image G.c)
  prices.max' (insert_nonempty _ _)
def ratioExcess (h : ℚ) (T : Edges G) (j : ℕ) :=
  univ.filter fun e => G.scanUpper h j e < (G.bottleneck T e : ℝ)

/-! ## Ascending through price bands -/

structure Grid where
  phase : ℚ
  first : ℤ
  count : ℕ

namespace Grid
def top (p : Grid) (i : ℕ) : ℚ := p.phase * qGrid ^ (p.first + i)
def word (p : Grid) : Word :=
  ratWord p.phase ++ ratWord p.first ++ natWord p.count
end Grid

def band (d : Guide G) (p : Grid) (i : ℕ) : Edges G :=
  univ.filter fun e => p.top i / qGrid < d e ∧ d e ≤ p.top i
def bands (d : Guide G) (p : Grid) : Prop :=
  1 ≤ p.phase ∧ p.phase < qGrid ∧ 0 < p.count ∧ (G.band d p 0).Nonempty ∧
  (G.band d p (p.count-1)).Nonempty ∧ ∀ e ∈ G.links, ∃ i < p.count, e ∈ G.band d p i
/-- Candidate phases for the relaxation are one and the price breakpoints. -/
def grid (d : Guide G) (p : Grid) : Prop :=
  G.bands d p ∧ (p.phase = 1 ∨ ∃ i < p.count, ∃ e, p.top i = d e)
def upper (d : Guide G) (p : Grid) : Guide G := fun e =>
  ∑ i ∈ range p.count, if e ∈ G.band d p i then p.top i else 0
def pending (d : Guide G) (p : Grid) (i : ℕ) : Edges G :=
  univ.filter fun e => p.top i / qGrid < d e
def oldParts (d : Guide G) (p : Grid) (i : ℕ) :=
  G.components (univ \ G.pending d p i)
def childrenAt (d : Guide G) (p : Grid) (i : ℕ) (C : Shore G) :=
  (G.oldParts d p i).filter (· ⊆ C)
def bandExcess (d : Guide G) (p : Grid) (x : Point G) (i : ℕ) :=
  G.mass x (G.pending d p i) - (G.oldParts d p i).card + 1
def excessD (d : Guide G) (p : Grid) (x : Point G) : ℝ :=
  ∑ i ∈ range p.count, p.top i * G.bandExcess d p x i
def gridWeight (d : Guide G) (p : Grid) : ℝ :=
  ∑ i ∈ range p.count, (p.top i : ℝ) *
    ((G.oldParts d p i).card - (G.oldParts d p (i+1)).card : ℕ)
def largeWeight (d : Guide G) (p : Grid) : ℝ :=
  ∑ i ∈ range p.count, ∑ C ∈ G.oldParts d p (i+1),
    let r := (G.childrenAt d p i C).card
    if largeL < r then (p.top i : ℝ) * (r-1 : ℕ) else 0

def halfSlack (x : Point G) (v : Shore G) :=
  if v = univ then 0 else G.mass x (G.cut univ v) / 2 - 1
def away (A : Edges G) (v : Shore G) :=
  A.filter fun e => (G.ends e).1 ∉ v ∧ (G.ends e).2 ∉ v
def betweenParts (v w : Shore G) :=
  (G.cut univ v) ∩ (G.cut univ w)
def penaltyBound (j : ℕ) (flagged : Prop) : ℝ :=
  (1 + 4*(largeL : ℝ))^j * (5*(rho : ℝ) + if flagged then (tinyT : ℝ) else 0)

/-- At a sole crossing, contract all bridges with enough reserve witnesses.
Using cuts on the original labels also accounts for arbitrary placements of
the other components. -/
def exposedBridges (x : Point G) (A R : Edges G) : Edges G :=
  A.filter fun f => G.bridge A f ∧
    G.mass x (G.cut R (G.component (A.erase f) (G.ends f).1)) < rho
def exposed (x : Point G) (A R : Edges G) (S : Shore G) :=
  ∃ f ∈ G.exposedBridges x A R, G.cut A S = {f}
def working (x : Point G) (A R : Edges G) :=
  G.components (A \ G.exposedBridges x A R)
def unprotected (x : Point G) (A R X : Edges G) :=
  (X \ A).filter fun e => ∃ S, G.exposed x A R S ∧ e ∈ G.cut X S

structure Climb (G : Graph) where
  d : Guide G
  p : Grid
  x : Point G

/-- At band i, bought precedes the optional reset and entry follows it.
Store the repair list of each small merger and the open-chain connectors
of each large merger. All cuts use the same connectors, even after a reset. -/
structure Trace (G : Graph) where
  bought : ℕ → Edges G
  entry : ℕ → Edges G
  flags : ℕ → Finset (Shore G)
  saving : ℕ → Finset (Shore G)
  stored : ℕ → Shore G → Edges G
  connectors : ℕ → Shore G → Edges G
  residue : ℕ

namespace Climb
variable {G : Graph} (a : Climb G)

def valid := G.context a.x ∧ G.admissible a.d ∧ G.grid a.d a.p
def parts := G.oldParts a.d a.p
def kids := G.childrenAt a.d a.p
def now := G.band a.d a.p
def rest := G.pending a.d a.p
def insideMass (i : ℕ) (v : Shore G) :=
  G.mass a.x (G.internal (a.rest i) v)
def account (i : ℕ) (v : Shore G) := G.halfSlack a.x v + a.insideMass i v
def U (i : ℕ) (C : Shore G) := ∑ v ∈ a.kids i C, a.account i v
def F (i : ℕ) (C : Shore G) := 1 + a.U i C / rho + a.account (i+1) C
def external (i : ℕ) (C : Shore G) :=
  (G.internal (a.now i) C).filter fun e => ∃ v ∈ a.kids i C, e ∈ G.cut univ v
def eligibleChild (i : ℕ) (v : Shore G) :=
  G.halfSlack a.x v ≤ rho ∧
    2 * a.insideMass i v + G.mass a.x (G.cut (a.rest (i+1)) v) ≤ 1/20
def large (i : ℕ) (C : Shore G) :=
  C ∈ a.parts (i+1) ∧ largeL < (a.kids i C).card
def reserve (i : ℕ) (A : Edges G) :=
  ((range i).biUnion fun j => (a.parts j).biUnion (G.internal (a.now j))) \ A
def prefixOK (i : ℕ) (A : Edges G) :=
  G.free ⊆ A ∧ Disjoint A (a.rest i) ∧ G.components A = a.parts i
def blocks (i : ℕ) (A : Edges G) (v : Shore G) :=
  (G.working a.x A (a.reserve i A)).filter (· ⊆ v)
def leaves (i : ℕ) (A : Edges G) (v : Shore G) :=
  (a.blocks i A v).filter fun B => (G.cut A B).card = 1
def onPaths (i : ℕ) (A : Edges G) (v : Shore G) (removed : Edges G) :=
  ∀ B ∈ a.blocks i A v, (G.cut (A \ removed) B).card ≤ 2
def terminals (i : ℕ) (A : Edges G) (v : Shore G) :=
  (a.blocks i A v).filter fun B => (G.cut A B).card ≤ 1

/-- The numerical requirements of (asc-cert). The history below specifies
which penalty is maintained on each exposed shore. -/
def cert (i : ℕ) (A : Edges G) (S : Shore G) (b : ℝ) (P : Penalty G) :=
  let L := a.reserve i A ∪ a.rest i
  let holds := fun y => 1 ≤ G.mass y (G.cut L S) + G.evalPenalty P y
  (∀ v ∈ P.cuts, G.proper v) ∧ G.evalPenalty P a.x ≤ b ∧ holds a.x ∧
  ∀ O, G.integral O → holds (G.incidence O) ∧ ∃ n : ℕ, G.evalPenalty P (G.incidence O) = n
def invariantAt (i : ℕ) (A : Edges G) (C : Shore G) (j : ℕ) (flag : Prop)
    (origin : Shore G → Penalty G → Prop) :=
  ∀ S, G.exposed a.x A (a.reserve i A) S → (G.cut (G.internal A C) S).Nonempty →
    ∃ P, origin S P ∧ a.cert i A S (penaltyBound j flag - rho) P
/-- The leaf bound needs only the numerical invariant. Every entry in a
history additionally requires the penalty obtained by tracing that shore. -/
def invariant (i : ℕ) (A : Edges G) (j : ℕ) (flags : Finset (Shore G))
    (origin : Shore G → Penalty G → Prop := fun _ _ => True) :=
  ∀ C ∈ a.parts i, a.invariantAt i A C j (C ∈ flags) origin

def candidateBlocks (i : ℕ) (A : Edges G) (C : Shore G) :=
  ((a.kids i C).filter (a.eligibleChild i)).biUnion (a.terminals i A)
def candidates (i : ℕ) (A : Edges G) (C : Shore G) :=
  let sites := (a.candidateBlocks i A C).biUnion id
  G.internal (a.external i C) sites

/-- The nonexceptional small purchase protects regular omissions before
contracting the children, and the stored list protects all omissions. -/
def smallRule (i : ℕ) (A : Edges G) (C : Shore G) (Y Z : Edges G) :=
  let X := a.external i C
  let r := (a.kids i C).card
  let R := a.reserve (i+1) (A ∪ Y)
  let D := G.unprotected a.x (A ∪ Y) R X
  let sites := ((a.kids i C).biUnion (a.terminals i A)).biUnion id
  Y ⊆ X ∧ Z ⊆ X ∧
  if rho < a.U i C ∨ rho < G.halfSlack a.x C ∨ C = univ then
    D = ∅ ∧ Z = ∅ ∧ (Y.card : ℝ) ≤ 4 * (r + 4 * a.U i C)
  else
    Y.card ≤ 2*(r-1) ∧ Disjoint D (G.internal X sites) ∧
    (∀ S, G.cut A S = ∅ → (G.cut D S).Nonempty → 2 ≤ (G.cut Y S).card) ∧
    Z.card ≤ 4*largeL ∧ G.unprotected a.x (A ∪ Y ∪ Z) R X = ∅

/-- Connectors form disjoint open chains on eligible children. Allow two
incidences on a point, one at each terminal on a nontrivial path. -/
def openChains (i : ℕ) (A : Edges G) (C : Shore G) (K : Edges G) :=
  K ⊆ a.candidates i A C ∧
  (∃ B ⊆ A, G.components B = G.components A ∧ G.forest (B ∪ K)) ∧
  ∀ v ∈ a.kids i C, (G.cut K v).card ≤ 2 ∧
    ∀ B ∈ a.leaves i A v, (G.cut K B).card ≤ 1

def longLabels (i : ℕ) (C : Shore G) (K D : Edges G) :=
  D.filter fun e => ¬ ∃ v ∈ a.kids i C, ∃ w ∈ a.kids i C, v ≠ w ∧
    e ∈ G.betweenParts v w ∧ (K ∩ G.betweenParts v w).Nonempty

/-- The cut tests for the end witnesses and the undoubled banks. A crossing
of a nonconsecutive label can contribute to the error only in saving mode. -/
def chainTests (i : ℕ) (A : Edges G) (C : Shore G) (save : Prop) (Y K : Edges G) :=
  let R := a.reserve (i+1) (A ∪ Y)
  let D := G.unprotected a.x (A ∪ Y) R (a.external i C)
  let long := a.longLabels i C K D
  a.openChains i A C K ∧ Disjoint D K ∧
  (∀ e ∈ D, G.joined (A ∪ K) (G.ends e).1 (G.ends e).2) ∧
  (¬ save → long = ∅) ∧
  ∀ S, G.exposed a.x (A ∪ Y) R S → (G.cut D S).Nonempty →
    G.mass a.x (G.cut long S) ≤ (if save then (tinyT : ℝ) else 0) ∧
    ((G.cut A S = ∅ ∧ (G.cut (D \ long) S = ∅ ∨
      ∃ v ∈ a.kids i C, ∃ w ∈ a.kids i C, v ≠ w ∧ a.eligibleChild i v ∧ a.eligibleChild i w ∧
        G.cut (Y ∪ (D \ long)) S ⊆ G.betweenParts v w)) ∨
     (∃ v ∈ a.kids i C, a.eligibleChild i v ∧ (G.cut (G.internal A v) S).Nonempty ∧
        G.proper (S \ v) ∧ G.proper (S ∪ v) ∧ G.away (G.cut D S) v ⊆ long))
def largeRule (i : ℕ) (A : Edges G) (C : Shore G) (save : Prop) (Y K : Edges G) :=
  Y ⊆ a.external i C ∧ (∀ u ∈ C, ∀ v ∈ C, G.joined (A ∪ Y) u v) ∧
    a.chainTests i A C save Y K

/-- The number of bands processed since the preceding reset. -/
def age (t : Trace G) (i : ℕ) : ℕ :=
  if i < t.residue then i else (i - t.residue) % periodB
def resetAt (t : Trace G) (i : ℕ) := i % periodB = t.residue
def resetRule (t : Trace G) (i : ℕ) :=
  if resetAt t i then
    let leaves := (a.parts i).biUnion (a.leaves i (t.bought i))
    ∃ chosen : Shore G, chosen ⊆ leaves.biUnion id ∧
      (∀ B ∈ leaves, (B ∩ chosen).card = 1) ∧
      t.entry i = t.bought i ∪ (range i).biUnion fun j =>
        ((a.parts (j+1)).filter fun C => (C ∩ chosen).Nonempty).biUnion (t.stored j)
  else t.entry i = t.bought i
def nextFlags (i : ℕ) (flags saving : Finset (Shore G)) :=
  (a.parts (i+1)).filter fun C => C ∈ saving ∨
    ∃ v ∈ a.kids i C, v ∈ flags ∧ (¬ a.large i C ∨ ¬ a.eligibleChild i v)
def permitted (i : ℕ) (flags saving : Finset (Shore G)) :=
  ∀ C ∈ saving, a.large i C ∧ ∀ v ∈ a.kids i C, a.eligibleChild i v → v ∉ flags
def largeBudget (i : ℕ) (C : Shore G) (save : Prop) : ℝ :=
  let r : ℝ := (a.kids i C).card
  let b := penaltyBound periodB (¬ save)
  (if save then 2-(beta : ℝ) else 2) * (r-1) + 10^6 * (b*r + a.F i C) +
    if save then (2*b*r + 2*a.U i C)/tinyT else 0
def bandStep (t : Trace G) (i : ℕ) :=
  let A := t.entry i
  let B := t.bought (i+1)
  A ⊆ B ∧ B \ A ⊆ (a.parts (i+1)).biUnion (a.external i) ∧ a.prefixOK (i+1) B ∧
  t.flags (i+1) = a.nextFlags i (t.flags i) (t.saving i) ∧
  ∀ C ∈ a.parts (i+1),
    let Y := G.internal (B \ A) C
    let Z := t.stored i C
    let K := t.connectors i C
    if a.large i C then
      Z = ∅ ∧ a.largeRule i A C (C ∈ t.saving i) Y K ∧
        (Y.card : ℝ) ≤ a.largeBudget i C (C ∈ t.saving i)
    else K = ∅ ∧
      if (a.kids i C).card < 2 then Y = ∅ ∧ Z = ∅
      else a.smallRule i A C Y Z

/-- A flag stops at the first large ancestor whose direct child carrying
the flag is eligible. -/
def receives (C : Shore G) (j : ℕ) (D : Shore G) :=
  a.large j D ∧ ∃ v ∈ a.kids j D, C ⊆ v ∧ a.eligibleChild j v
def firstReceiver (i : ℕ) (C : Shore G) (j : ℕ) (D : Shore G) :=
  i < j ∧ a.receives C j D ∧ ∀ k, i < k → k < j → ∀ E, ¬ a.receives C k E

/-! Replay the history on a single physical shore, as in lem:encoding.
At a sole unmarked crossing every omitted exterior crossing is deferred.
The reserve consists of internal labels and is handled separately. -/
def fresh (t : Trace G) (i : ℕ) (C S : Shore G) :=
  G.cut (a.external i C \ t.bought (i+1)) S

def shifted (S v : Shore G) (D : Edges G) (P : Penalty G) :=
  G.proper v ∧ G.proper (S \ v) ∧ G.proper (S ∪ v) ∧
    P = ⟨(G.away D v).sort (· ≤ ·), [v]⟩

/-- At a large merger with fresh deferrals, replace the entire penalty.
Use the box for long deferrals alone, the connector bank for consecutive
ones, or the shift of the split child. Order the bank by the shore S. -/
def freshPenalty (t : Trace G) (i : ℕ) (C S : Shore G) (P : Penalty G) :=
  let D := a.fresh t i C S
  let long := a.longLabels i C (t.connectors i C) D
  if G.cut (t.entry i) S = ∅ then
    if D = long then P = ⟨long.sort (· ≤ ·), []⟩
    else ∃ v ∈ a.kids i C, ∃ w ∈ a.kids i C, v ⊆ S ∧ Disjoint w S ∧
      a.eligibleChild i v ∧ a.eligibleChild i w ∧ G.proper (v ∪ w) ∧
      G.cut (t.bought (i+1)) S ∪ (D \ long) ⊆ G.betweenParts v w ∧
      P = ⟨long.sort (· ≤ ·), [v,w]⟩
  else ∃ v ∈ a.kids i C, a.eligibleChild i v ∧
    (G.cut (G.internal (t.entry i) v) S).Nonempty ∧ G.away D v ⊆ long ∧
    shifted S v long P

/-- Pass through a band before the next optional reset. A transfer keeps
the same shore and appends every fresh deferral, including those incident
to a set shifted at an earlier level. A new small-merger bridge starts at zero. -/
def stepPenalty (t : Trace G) (i : ℕ) (S : Shore G) (previous : Penalty G → Prop)
    (P : Penalty G) :=
  ∃ C ∈ a.parts (i+1), (G.cut (G.internal (t.bought (i+1)) C) S).Nonempty ∧
    let D := a.fresh t i C S
    if a.large i C ∧ D.Nonempty then a.freshPenalty t i C S P
    else if G.cut (t.entry i) S = ∅ then D = ∅ ∧ P = ⟨[],[]⟩
    else ∃ v ∈ a.kids i C, (G.cut (G.internal (t.entry i) v) S).Nonempty ∧
      if a.large i C ∧ a.eligibleChild i v then shifted S v ∅ P
      else ∃ Q, previous Q ∧ P = ⟨Q.coords ++ D.sort (· ≤ ·), Q.cuts⟩

/-- Rebuild after the stored lists have been purchased (lem:reset). Find
the latest still-deferred crossing. For a saving source with a long crossing
in an unflagged component, shift the child where that source's flag stopped. -/
def resetPenalty (t : Trace G) (i : ℕ) (S : Shore G) (P : Penalty G) :=
  let deferred := fun j C => C ∈ a.parts (j+1) ∧ (G.cut (a.external j C \ t.entry i) S).Nonempty
  if ∃ j < i, ∃ C, deferred j C then
    ∃ j < i, ∃ C, deferred j C ∧ (∀ k, j < k → k < i → ∀ D, ¬ deferred k D) ∧
      if ¬ a.large j C then shifted S C ∅ P
      else if C ∈ t.saving j ∧ (a.longLabels j C (t.connectors j C) (a.fresh t j C S)).Nonempty ∧
          ¬ (∃ A ∈ t.flags i, C ⊆ A) then
        ∃ k < i, ∃ D, a.firstReceiver j C k D ∧ ∃ v ∈ a.kids k D,
          C ⊆ v ∧ a.eligibleChild k v ∧ shifted S v ∅ P
      else a.freshPenalty t j C S P
  else P = ⟨[],[]⟩

/-- Only a transfer needs the previous entry. Resets and replacements end
the backward trace. The free forest starts with the cut and upper box. -/
def entryPenalty (t : Trace G) : ℕ → Shore G → Penalty G → Prop
  | 0, _, P => P = ⟨[],[]⟩
  | i+1, S, P =>
    if resetAt t (i+1) then a.resetPenalty t (i+1) S P
    else a.stepPenalty t i S (entryPenalty t i S) P

def postPenalty (t : Trace G) (i : ℕ) (S : Shore G) :=
  a.stepPenalty t i S (a.entryPenalty t i S)

/-- Leaf demands use the traced penalty of the eligible child. Move crossing
reserve and noncandidate suffix labels into that penalty. An isolated child
uses its own cut with just the noncandidate suffix labels. -/
def terminalAt (t : Trace G) (i : ℕ) (C : Shore G) (T : Terminal G) :=
  let A := t.entry i
  T.blocks = a.candidateBlocks i A C ∧ T.labels = a.candidates i A C ∧
  (∀ B ∉ T.blocks, T.demand B = 0 ∧ T.penalty B = ⟨[],[]⟩) ∧
  ∀ B ∈ T.blocks,
    if G.cut A B = ∅ then
      T.demand B = 2 ∧ T.penalty B = ⟨(G.cut (a.rest i \ T.labels) B).sort (· ≤ ·), []⟩
    else
      T.demand B = 1 ∧ ∃ v ∈ a.kids i C, a.eligibleChild i v ∧ B ∈ a.leaves i A v ∧
        ∃ P, a.entryPenalty t i B P ∧ a.cert i A B (penaltyBound (age t i) (v ∈ t.flags i) - rho) P ∧
          let extra := G.cut ((a.reserve i A ∪ a.rest i) \ T.labels) B
          T.penalty B = ⟨P.coords ++ extra.sort (· ≤ ·), P.cuts⟩

/-- A prefix ending before the optional reset at level n. The entry
invariants are required only at earlier levels. -/
def history (t : Trace G) (n : ℕ) :=
  t.residue < periodB ∧ t.bought 0 = G.free ∧ t.flags 0 = ∅ ∧
  ∀ i < n, a.resetRule t i ∧ a.prefixOK i (t.entry i) ∧
    a.invariant i (t.entry i) (age t i) (t.flags i) (a.entryPenalty t i) ∧
    a.permitted i (t.flags i) (t.saving i) ∧ a.bandStep t i
def resetBound (r : ℕ) : ℝ :=
  ∑ i ∈ (range a.p.count).filter (fun i => i % periodB = r),
    12 * (largeL : ℝ) * a.p.top i * G.mass a.x (a.rest i) / ((qGrid : ℝ)-1)
def resetCost (t : Trace G) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (G.cost a.d (t.entry i \ t.bought i) : ℝ)

/-- Adjacent mergers in the flag forest have opposite colors. -/
def plan (t : Trace G) :=
  (∀ r < periodB, a.resetBound t.residue ≤ a.resetBound r) ∧
  (∀ i < a.p.count, ∀ C ∈ t.saving i, a.large i C) ∧
  (∀ i < a.p.count, ∀ C, a.large i C → ∀ j < a.p.count,
    ∀ D, a.firstReceiver i C j D →
      (C ∈ t.saving i ↔ D ∉ t.saving j)) ∧
  G.largeWeight a.d a.p / 2 ≤ ∑ i ∈ range a.p.count, ∑ C ∈ t.saving i,
    (a.p.top i : ℝ) * ((a.kids i C).card - 1 : ℕ)
def ready (t : Trace G) (i : ℕ) :=
  a.valid ∧ a.plan t ∧ i < a.p.count ∧ a.history t i ∧ a.resetRule t i ∧ a.prefixOK i (t.entry i) ∧
    a.invariant i (t.entry i) (age t i) (t.flags i) (a.entryPenalty t i) ∧
    a.permitted i (t.flags i) (t.saving i)
end Climb

/-- For (M), range over prefixes satisfying the purchase rules, including
all permitted choices at ties. Each terminal penalty must follow the recorded
prefix. The query generating the row is independent of the vector testing it. -/
def hist (d : Guide G) (p : Grid) (T : Terminal G) :=
  ∃ (x : Point G) (t : Trace G) (i : ℕ) (C : Shore G),
    let a : Climb G := ⟨d,p,x⟩
    a.ready t i ∧ a.large i C ∧ a.terminalAt t i C T

/-- Encode the finite prefix, indexing repair lists and connectors by cluster.
The terminal index records the resulting penalties once. -/
def Climb.traceWord {G : Graph} (a : Climb G) (t : Trace G) (n : ℕ) : Word :=
  let entry := fun i =>
    setWord (t.bought i) ++ setWord (t.entry i) ++ familyWord (t.flags i) ++ familyWord (t.saving i)
  let band := fun i =>
    let records := (a.parts (i+1)).val.map fun C =>
      setWord C ++ setWord (t.stored i C) ++ setWord (t.connectors i C)
    entry i ++ listWord id (records.sort (· ≤ ·))
  natWord t.residue ++ listWord band (List.range n) ++ entry n

/-! Local purchases on the working quotient. Vertices here represent blocks after
contraction. The labels of the working forest F are available at no charge.
X consists of the current exterior labels and R records temporary splits. -/

def betweenChildren (F X : Edges G) : Prop :=
  ∀ e ∈ X, ¬ G.joined F (G.ends e).1 (G.ends e).2

def sameLocalBank (F : Edges G) (e f : E G) : Prop :=
  ∀ D ∈ G.components F, e ∈ G.cut univ D ↔ f ∈ G.cut univ D

def localTerminals (F : Edges G) (e : E G) : Prop :=
  G.degree F (G.ends e).1 ≤ 1 ∧ G.degree F (G.ends e).2 ≤ 1

def protectedLabel (A : Edges G) (e : E G) : Prop :=
  G.robust A (G.ends e).1 (G.ends e).2

def localDeferrals (F X H : Edges G) : Edges G :=
  (X \ H).filter fun e => ¬ G.protectedLabel (F ∪ H) e

/-- Only eligible old children participate in the matching. None is split.
The degree bound gives opposite terminals at a nonsingleton used twice. -/
def provisional (F X R J : Edges G) (U : Finset (Shore G)) : Prop :=
  G.forest F ∧ G.betweenChildren F X ∧ R ⊆ F ∧ G.paths (F \ R) ∧
  U ⊆ G.components F ∧ (∀ D ∈ U, G.internal R D = ∅) ∧
  J ⊆ G.internal X (U.biUnion id) ∧ ∀ v, G.degree ((F \ R) ∪ J) v ≤ 2

def openPieces (P J : Edges G) : Finset (Shore G) :=
  (G.components (P ∪ J)).filter fun C => G.forest (G.internal (P ∪ J) C)

def twoCycleCount (P J : Edges G) : ℕ :=
  2 * (((G.components (P ∪ J)) \ G.openPieces P J).filter fun C =>
    (G.internal J C).card = 2).card

def nonterminalMass (F X : Edges G) (U : Finset (Shore G)) (x : Point G) : ℝ :=
  ∑ v ∈ (U.biUnion id).filter (fun v => 2 ≤ G.degree F v), G.mass x (G.cut X {v})

def consecutive (F J : Edges G) (e : E G) : Prop :=
  ∃ j ∈ J, G.sameLocalBank F e j

/-- Restoring R is implicit in F ∪ H. A surviving bridge cut cannot separate
an omitted connector. Deferrals are confined to single open chains. -/
def chainPurchase (F X R J H : Edges G) : Prop :=
  H ⊆ X ∧ (∀ j ∈ J \ H, G.protectedLabel (F ∪ H) j) ∧
  (∀ e ∈ X \ H, G.joined (F ∪ H) (G.ends e).1 (G.ends e).2) ∧
  ∀ e ∈ G.localDeferrals F X H, ∃ C ∈ G.openPieces (F \ R) J, e ∈ G.internal X C

def openCrossings (F X J H : Edges G) (S : Shore G) : Edges G :=
  (G.cut (G.localDeferrals F X H) S).filter fun e => ¬ G.consecutive F J e

/-! Complementary banks. The merger C can be a proper part of the ambient
graph. In particular its children's cut slacks include incidence outside C. -/

def bankChildren (F : Edges G) (C : Shore G) :=
  (G.components F).filter fun D => D ⊆ C

def bankInstance (F X R : Edges G) (C : Shore G) (U : Finset (Shore G)) (x : Point G) :=
  G.forest F ∧ (G.bankChildren F C).biUnion id = C ∧ 4 ≤ (G.bankChildren F C).card ∧
  G.betweenChildren F X ∧ X ⊆ G.internal univ C ∧
  (∀ v ∈ C, ∀ w ∈ C, G.joined (F ∪ X) v w) ∧
  R ⊆ G.internal F C ∧ (∀ v ∈ C, G.degree (F \ R) v ≤ 2) ∧
  U ⊆ G.bankChildren F C ∧ (∀ D ∈ U, G.internal R D = ∅) ∧
  (∀ e, 0 ≤ x e) ∧ ∀ S, G.proper S → 2 ≤ G.mass x (G.cut univ S)

/-- Two distinct opposite choices complete the old paths to a cycle, also
when the two incidence positions of an isolated child coincide. -/
def oppositeChoices (F : Edges G) (e f : E G) : Prop :=
  e ≠ f ∧ G.sameLocalBank F e f ∧
  ∀ v, 0 < G.degree {e, f} v → G.degree (F ∪ {e, f}) v ≤ 2

/-- Every label in a complementary bank counts toward its weight. -/
def complementaryLabels (F X : Edges G) (U : Finset (Shore G)) : Edges G :=
  (G.internal X (U.biUnion id)).filter fun e =>
    ∃ a ∈ X, ∃ b ∈ X, G.sameLocalBank F e a ∧ G.oppositeChoices F a b

def childSlack (x : Point G) (D : Shore G) : ℝ :=
  (G.mass x (G.cut univ D) - 2) / 2

def bankDeficit (Y : Edges G) (x : Point G) (D : Shore G) : ℝ :=
  2 + 2 * G.childSlack x D - G.mass x (G.cut Y D)

/-- J designates one connector per chain bank. Its incident children lie
in U. Every end bank has a second, complementary purchased label. -/
def bankChains (F X H J : Edges G) (U : Finset (Shore G)) : Prop :=
  J ⊆ H ∧ J ⊆ G.internal X (U.biUnion id) ∧ G.forest (F ∪ J) ∧
  (∀ v ∈ U.biUnion id, G.degree (F ∪ J) v ≤ 2) ∧
  (∀ j ∈ J, ∃ f ∈ X, G.oppositeChoices F j f) ∧
  ∀ D ∈ U, ∀ j ∈ J, G.cut J D = {j} → ∃ f ∈ H, G.oppositeChoices F j f

/-! ## Cycle assembly and the price inequality (H) -/

/-- All threshold components, including singleton leaves. -/
def clusters (d : Guide G) : Finset (Shore G) :=
  (univ.image fun v : V G => ({v} : Shore G)) ∪
    (insert 0 (univ.image d)).biUnion fun t => G.components (univ.filter fun e => d e ≤ t)
def clusterPrice (d : Guide G) (A : Shore G) : ℝ :=
  if A.card ≤ 1 then 0 else
    sInf {t | ∃ u ∈ insert 0 (univ.image d), t = (u : ℝ) ∧
      A ∈ G.components (univ.filter fun e => d e ≤ u)}
def children (d : Guide G) (C : Shore G) :=
  (G.clusters d).filter fun A => A ⊂ C ∧ ¬ ∃ B ∈ G.clusters d, A ⊂ B ∧ B ⊂ C
def heavyWeight (d : Guide G) (L : ℕ) : ℝ :=
  ∑ A ∈ G.clusters d, let b := (G.children d A).card
                       if L < b then G.clusterPrice d A * (b-1 : ℕ) else 0
def spaced (d : Guide G) (q : ℝ) :=
  (∀ e, 0 ≤ d e ∧ (d e = 0 ↔ e ∈ G.free)) ∧
    ∀ e f, 0 < d e → d e < d f → q * d e ≤ d f
def priceRow (q : ℝ) (L : ℕ) (d : Guide G) (H : Edges G) (y : Point G) :=
  let lambda := 10^7 * (L : ℝ) / (q - 1)
  (G.cost d H : ℝ) ≤ G.dot d y + 10^4 * G.heavyWeight d L + 2*lambda*(G.dot d y - G.mst d)

/-- Fix the deterministic procedure that generates the row for each priced
graph. Its input does not contain the fractional query or the comparison set. -/
def assembles (M : Machine) (q : ℝ) (L : ℕ) :=
  ∀ (N : Graph) (d : Guide N), N.normal → N.feasible univ → 1 < N.k → N.spaced d q →
    ∃ H, M.runs (graphWord N ++ guideWord d) (setWord H) ∧ N.feasible H ∧
      ∀ O, N.integral O → N.priceRow q L d H (N.incidence O)

/-- Two exits encode a virtual edge between their inside endpoints.
For S ⊆ C this contributes one exactly when the endpoints are separated. -/
def virtualCross (X : Edges G) (S : Shore G) : ℕ := if (G.cut X S).card = 1 then 1 else 0
def stateIndex (d : Guide G) (u : Point G) (C : Shore G) (X : Edges G) :=
  C ∈ G.clusters d ∧ 2 ≤ C.card ∧
    if C = univ then X = ∅ else
      G.mass u (G.cut univ C) ≤ 201/100 ∧ X ⊆ G.cut univ C ∧ X.card = 2
def statePurchase (C : Shore G) (X H : Edges G) :=
  H ⊆ G.internal univ C ∧ ∀ S ⊂ C, S.Nonempty →
    1 ≤ (G.cut H S).card ∧ 2 ≤ (G.cut H S).card + G.virtualCross X S
structure State (G : Graph) where
  cluster : Shore G
  exits : Edges G
  bought : Edges G
def stateWord (a : State G) : Word := setWord a.cluster ++ setWord a.exits ++ setWord a.bought
def stateTable (d : Guide G) (u : Point G) (C : Shore G) (table : List (State G)) :=
  ∀ a ∈ table, a.cluster ⊂ C ∧ G.stateIndex d u a.cluster a.exits ∧
    G.statePurchase a.cluster a.exits a.bought
def canStop (C : Shore G) (X : Edges G) (F : Shore G) (a : State G) :=
  a.cluster = F ∧ a.exits ⊆ G.internal univ C ∪ X ∧ (G.cut X F).card ≤ 1
def stopPrice (d : Guide G) (C : Shore G) (X : Edges G) (table : List (State G))
    (F : Shore G) : ℝ :=
  if F.card = 1 then 0 else
    sInf {v | ∃ a ∈ table, G.canStop C X F a ∧
      v = ((G.cost d a.bought + G.cost d (G.internal a.exits C) : ℚ) : ℝ)}
def frontier (d : Guide G) (C : Shore G) (X : Edges G) (table : List (State G))
    (𝓕 : Finset (Shore G)) :=
  𝓕.biUnion id = C ∧ (∀ F ∈ 𝓕, ∀ D ∈ 𝓕, F ≠ D → Disjoint F D) ∧
  ∀ F ∈ 𝓕, F ⊂ C ∧ F ∈ G.clusters d ∧ (F.card = 1 ∨ ∃ a ∈ table, G.canStop C X F a)
def interCluster (C : Shore G) (𝓕 : Finset (Shore G)) :=
  (G.internal univ C).filter fun e => ∃ F ∈ 𝓕, e ∈ G.cut univ F
/-- Test the quotient using unions of whole members. After deleting a
member, drop its incident labels and the virtual edge if incident. -/
def joinsFrontier (C : Shore G) (X : Edges G) (𝓕 : Finset (Shore G)) (B : Edges G) :=
  B ⊆ G.interCluster C 𝓕 ∧
  (∀ 𝓢 ⊂ 𝓕, 𝓢.Nonempty →
    2 ≤ (G.cut B (𝓢.biUnion id)).card + G.virtualCross X (𝓢.biUnion id)) ∧
  ∀ F ∈ 𝓕, 1 < F.card → ∀ 𝓢 ⊂ 𝓕.erase F, 𝓢.Nonempty →
    let S := 𝓢.biUnion id
    (G.cut (G.internal B (C \ F)) S).Nonempty ∨ (G.cut X F = ∅ ∧ G.virtualCross X S = 1)

/-! ## The strengthened relaxation (def:Pdiamond)

The fixed assembly machine determines (H) at the upper grid prices. For
(M), the generating query in the history is independent of the tested
point. Individual demands are redundant consequences of ordinary rows. -/
def diamond (assembly : Machine) (x : Point G) :=
  G.ordinary x ∧ G.thinFeasible kappa x ∧
  ∀ d, G.admissible d → ∀ p, G.grid d p →
    (∀ T, G.hist d p T → ∀ U J, G.rowIndex T U J → G.terminalRow T U J x) ∧
    (1 < G.k → ∀ H, assembly.runs (graphWord G ++ guideWord (G.upper d p)) (setWord H) →
      G.priceRow qGrid largeL (G.upper d p) H x)
def zDiamond (assembly : Machine) : ℝ := sInf {v | ∃ x, G.diamond assembly x ∧ v = G.z x}

/-- On an ordinary query a separating answer must identify a row of
(I), (M) or (H), with all indices needed to recover its coefficients. -/
def separatesDiamond (assembly : Machine) (x : Point G) (w : Word) :=
  (∃ v, w = false :: v ∧ G.thinViolation kappa x v) ∨
  ∃ d p v, G.admissible d ∧ G.grid d p ∧ w = true :: (guideWord d ++ p.word ++ v) ∧
    ((∃ T u, G.hist d p T ∧ v = false :: u ∧ G.oddViolation T x u) ∨
     (1 < G.k ∧ ∃ H, assembly.runs (graphWord G ++ guideWord (G.upper d p)) (setWord H) ∧
        v = true :: setWord H ∧ ¬ G.priceRow qGrid largeL (G.upper d p) H x))

end Graph
end WeightedECSS
