module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

/-! Finite labelled multigraphs and the benchmarks of bounded-weights-paper.tex.
A cut description of paths avoids identifying parallel edge labels. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
open Classical
attribute [local instance] propDecidable
set_option autoImplicit false
namespace BoundedWeights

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

def sigma (K : ℚ) : ℚ := 1 / (10^17 * K^6)
def eta (K : ℚ) : ℚ := 1 / (10^19 * K^6)
def gamma (K : ℚ) : ℚ := 1 / (10^8 * K^3)
def thinness (K : ℚ) : ℕ := ⌈1 / eta K⌉₊
def nextPower (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n
def layers (K : ℚ) : ℕ := nextPower ⌈100*K⌉₊

namespace Graph
variable (G : Graph)
def free : Edges G := univ.filter fun e => G.c e = 0
def links : Edges G := univ \ G.free
def price (A : Edges G) : ℚ := ∑ e ∈ A, G.c e
def spend (x : Point G) (A : Edges G) : ℝ := ∑ e ∈ A, (G.c e : ℝ) * x e
def z (x : Point G) := G.spend x G.links
def cut (A : Edges G) (S : Shore G) := A.filter fun e => ¬ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∈ S)
def proper (S : Shore G) := S.Nonempty ∧ S ≠ univ
def separates (S : Shore G) (u v : V G) := u ∈ S ∧ v ∉ S
def joined (A : Edges G) (u v : V G) := ∀ S, G.separates S u v → (G.cut A S).Nonempty
def robust (A : Edges G) (u v : V G) := ∀ S, G.separates S u v → 2 ≤ (G.cut A S).card
def feasible (A : Edges G) := ∀ S, G.proper S → 2 ≤ (G.cut A S).card
def purchase (H : Edges G) := H ⊆ G.links ∧ G.feasible (G.free ∪ H)
def opt : ℝ := sInf {v | ∃ H, G.feasible H ∧ v = (G.price H : ℝ)}
def bounded (K : ℚ) := ∀ e f, 0 < G.c e → 0 < G.c f → G.c e ≤ K * G.c f
def minCost : ℚ := if h : (univ : Edges G).Nonempty then (univ.image G.c).min' (h.image _) else 0
def surplus : Graph := { G with c := fun e => max 0 (G.c e - G.minCost), nonneg := fun _ => le_max_left _ _ }
def bridge (A : Edges G) (e : E G) := e ∈ A ∧ ¬ G.joined (A.erase e) (G.ends e).1 (G.ends e).2
def forest (A : Edges G) := ∀ e ∈ A, G.bridge A e
def tree (T : Edges G) := G.forest T ∧ ∀ u v, G.joined T u v
def degree (A : Edges G) (v : V G) := (G.cut A {v}).card
def paths (A : Edges G) := G.forest A ∧ ∀ v, G.degree A v ≤ 2
def component (A : Edges G) (v : V G) : Shore G := univ.filter (G.joined A v)
def components (A : Edges G) := univ.image (G.component A)
def k := (G.components G.free).card
def exterior (A : Edges G) := G.links.filter fun e => ¬ G.joined A (G.ends e).1 (G.ends e).2
def lo := G.exterior G.free
def internalPrice (x : Point G) := G.spend x (G.links \ G.lo)
def slack (x : Point G) := (∑ e ∈ G.links, x e) - G.k
def delta (x : Point G) := (G.internalPrice x + ∑ e ∈ G.lo, G.c e * (x e)^2) / G.z x
def bank (u v : V G) : Edges G := univ.filter fun e => G.ends e = (u,v) ∨ G.ends e = (v,u)
def normal (K : ℚ) := G.forest G.free ∧ (∀ e, (G.ends e).1 ≠ (G.ends e).2) ∧
  (∀ u v, (G.bank u v).card ≤ 2) ∧ ∀ e ∈ G.links, 1 ≤ G.c e ∧ G.c e ≤ K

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
def thinRow (K : ℚ) (x : Point G) (T : Edges G) (U : Finset (Edges G)) :=
  ((1 - eta K) * G.familyPrice T U * G.h T (thinness K) U : ℚ) ≤ G.spend x (G.links \ T)
def thinFeasible (K : ℚ) (x : Point G) := ∀ T, G.treeFor T → ∀ r U, G.reference T r U → G.thinRow K x T U

/-- One index per original cut and box row. Negative upper-bound coefficients
are rounded upward with the same ceiling as positive coefficients. -/
inductive Row (G : Graph) where
  | cut (S : Shore G) | lower (e : E G) | upper (e : E G)
  deriving DecidableEq
def rowOK : Row G → Prop
  | .cut S => G.proper S
  | .lower e | .upper e => e ∈ G.links
def coeff : Row G → E G → ℤ
  | .cut S, e => if e ∈ G.cut G.links S then 1 else 0
  | .lower f, e => if e = f then 1 else 0
  | .upper f, e => if e = f then -1 else 0
def rhs : Row G → ℤ
  | .cut S => 2 - ((G.cut G.free S).card : ℤ)
  | .lower _ => 0
  | .upper _ => -1
def rowHolds (x : Point G) (r : Row G) := (G.rhs r : ℝ) ≤ ∑ e ∈ G.links, (G.coeff r e : ℝ) * x e
def cutFeasible (x : Point G) := ∀ r, G.rowOK r → G.rowHolds x r
def half (x : Point G) := G.cutFeasible x ∧ ∀ D : Finset (Row G), (∀ r ∈ D, G.rowOK r) →
  (⌈(∑ r ∈ D, (G.rhs r : ℚ)) / 2⌉ : ℝ) ≤
    ∑ e ∈ G.links, (⌈(∑ r ∈ D, (G.coeff r e : ℚ)) / 2⌉ : ℝ) * x e
def lp (K : ℚ) : ℝ := sInf {v | ∃ x, G.half x ∧ G.thinFeasible K x ∧ v = G.z x}
def weakLp (K : ℚ) : ℝ := sInf {v | ∃ x, G.cutFeasible x ∧ G.thinFeasible K x ∧ v = G.z x}

/-- The original-coordinate formulation puts a variable on every original
label, including those that cost zero. Unit prices here merely designate all
labels as variables in the cut system; the objective still uses G.c. -/
def allVariableGraph : Graph := { G with c := fun _ => 1, nonneg := fun _ => zero_le_one }

def context (K : ℚ) (x : Point G) := 1 ≤ K ∧ 2 ≤ G.n ∧ G.normal K ∧ G.feasible univ ∧ G.cutFeasible x

/-- A normalization certificate. Vertices are exactly the robust free components.
In each bank retain its two cheapest labels (all labels for a singleton bank). -/
structure Reduction (G N : Graph) where
  vertex : V G → V N
  edge : E N → E G
  scale : ℚ
def Reduction.valid {N : Graph} (R : Reduction G N) :=
  Function.Surjective R.vertex ∧ Function.Injective R.edge ∧ 0 < R.scale ∧
  (∀ u v, R.vertex u = R.vertex v ↔ G.robust G.free u v) ∧
  (∀ e, N.ends e = (R.vertex (G.ends (R.edge e)).1, R.vertex (G.ends (R.edge e)).2) ∧
    (N.ends e).1 ≠ (N.ends e).2 ∧ N.c e = R.scale * G.c (R.edge e)) ∧
  ∀ e, R.vertex (G.ends e).1 ≠ R.vertex (G.ends e).2 → e ∉ univ.image R.edge →
    ∃ i j, i ≠ j ∧ i ∈ N.bank (R.vertex (G.ends e).1) (R.vertex (G.ends e).2) ∧
      j ∈ N.bank (R.vertex (G.ends e).1) (R.vertex (G.ends e).2) ∧
      G.c (R.edge i) ≤ G.c e ∧ G.c (R.edge j) ≤ G.c e
def Reduction.liftEdges {N : Graph} (R : Reduction G N) (A : Edges N) := G.free ∪ A.image R.edge
def Reduction.word {N : Graph} (R : Reduction G N) : Word :=
  graphWord N ++ ratWord R.scale ++ (List.ofFn fun v => natWord (R.vertex v).val).flatten ++
    (List.ofFn fun e => natWord (R.edge e).val).flatten

def incidence (A : Edges G) : Point G := fun e => if e ∈ A then 1 else 0

end Graph

def listWord {α : Type} (enc : α → Word) (xs : List α) : Word :=
  natWord xs.length ++ xs.flatMap enc
def familyWord {G : Graph} (U : Finset (Edges G)) : Word :=
  listWord id ((U.val.map setWord).sort (· ≤ ·))
abbrev Arc (G : Graph) := E G × Bool
abbrev Arcs (G : Graph) := Finset (Arc G)
abbrev Pair (G : Graph) := Arcs G × Arcs G
abbrev Mix (α : Type) := List (α × ℚ)
def distribution {α : Type} (w : Mix α) := (∀ a ∈ w, 0 ≤ a.2) ∧ (w.map Prod.snd).sum = 1
def mean {α : Type} (w : Mix α) (f : α → ℝ) : ℝ := (w.map fun a => (a.2 : ℝ) * f a.1).sum
def mixWord {α : Type} (enc : α → Word) (w : Mix α) : Word :=
  listWord (fun a => enc a.1 ++ ratWord a.2) w
def phi (a v : ℝ) := if v ≤ a then v else a * (1 + Real.log (v/a))
def saving (s : ℝ) := s - Real.log (1+s)

namespace Graph
variable (G : Graph)
def arcEnds (a : Arc G) : V G × V G := if a.2 then (G.ends a.1).swap else G.ends a.1
def outTree (r : V G) (A : Arcs G) := A.card = G.n - 1 ∧
  ∀ S : Shore G, S.Nonempty → r ∉ S → ∃ a ∈ A, (G.arcEnds a).1 ∉ S ∧ (G.arcEnds a).2 ∈ S
def packedPair (r : V G) (D : Pair G) := G.outTree r D.1 ∧ G.outTree r D.2 ∧ Disjoint D.1 D.2
def arcPrice (D : Pair G) : ℝ := ∑ a ∈ D.1 ∪ D.2, (G.c a.1 : ℝ)
def packing (x : Point G) (r : V G) (w : Mix (Pair G)) := distribution w ∧
  (∀ d ∈ w, G.packedPair r d.1) ∧ ∀ a : Arc G,
    mean w (fun D => if a ∈ D.1 ∪ D.2 then 1 else 0) ≤ if a.1 ∈ G.free then 1 else x a.1
def arcsWord (A : Arcs G) := setWord ((univ : Edges G).filter fun e => (e,false) ∈ A) ++
  setWord ((univ : Edges G).filter fun e => (e,true) ∈ A)
def pairWord (D : Pair G) := G.arcsWord D.1 ++ G.arcsWord D.2
def connects (D : Pair G) (Q : Edges G) :=
  Q ⊆ G.lo ∧ Q ⊆ (D.1 ∪ D.2).image Prod.fst ∧ G.tree (G.free ∪ Q)
def minimumTree (D : Pair G) (Q : Edges G) (w : E G → ℝ) := G.connects D Q ∧
  ∀ Q', G.connects D Q' → (∑ e ∈ Q, w e) ≤ ∑ e ∈ Q', w e
def covers (T : Edges G) (U : Finset (Edges G)) := T ⊆ U.biUnion id
def initial (D : Pair G) (Q : Edges G) (r : V G) (U : Finset (Edges G)) :=
  let T := G.free ∪ Q
  G.reference T r U ∧ G.covers T U ∧ (G.familyPrice T U : ℝ) ≤ G.arcPrice D - G.price Q

/-- Each constructor is one possible execution of relative greedy, allowing ties.
A stopped run returns the family indexing its violated row. -/
inductive Greedy (K : ℚ) (x : Point G) (T : Edges G) :
    Finset (Edges G) → ℕ → Sum (Finset (Edges G)) (Edges G) → Prop where
  | done : Greedy K x T ∅ 0 (.inr ∅)
  | reject {U} : U.Nonempty → ¬ G.thinRow K x T U → Greedy K x T U 1 (.inl U)
  | step {U C n result} (buy : Edges G → E G) :
    G.thinRow K x T U → G.eligible T (thinness K) U C → G.ratio T U C = G.h T (thinness K) U →
    (∀ P ∈ C, buy P ∈ G.providers T P ∧ G.c (buy P) = G.shadowPrice T P) →
    Greedy K x T (U \ G.drop U C) n result →
    Greedy K x T U (n+1) (result.map id (fun A => A ∪ C.image buy))

def promote (R : Edges G) : Graph := { G with
  c := fun e => if e ∈ R then 1 else G.c e
  nonneg := fun e => by split <;> first | exact G.nonneg e | exact zero_le_one }
def extend (R : Edges G) (x : Point G) : Point (G.promote R) := fun e => if e ∈ R then 1 else x e
def pathContext (K : ℚ) (x : Point G) := G.context K x ∧ G.paths G.free ∧
  G.slack x ≤ gamma K * G.z x ∧ G.internalPrice x ≤ G.delta x * G.z x ∧ G.delta x ≤ 3 * gamma K
def demand (v : V G) := 2 - G.degree G.free v
def terminal (v : V G) := 0 < G.demand v
def terminalLinks : Edges G := G.lo.filter fun e => G.terminal (G.ends e).1 ∧ G.terminal (G.ends e).2
def terminals (S : Shore G) := S.filter G.terminal
def levelState (l : ℕ) := {C // C ∈ G.components G.free} → Fin l × Bool
def comp (v : V G) : {C // C ∈ G.components G.free} :=
  ⟨G.component G.free v, mem_image_of_mem _ (mem_univ v)⟩
def admissible {l : ℕ} (w : List (G.levelState l × ℝ)) :=
  (∀ a ∈ w, 0 ≤ a.2) ∧ (w.map Prod.snd).sum = 1 ∧
  ∀ A : Finset {C // C ∈ G.components G.free}, A.card ≤ 3 → ∀ f : G.levelState l,
    ((w.filter fun a => ∀ i ∈ A, a.1 i = f i).map Prod.snd).sum = 1 / (2 * (l : ℝ)) ^ A.card
def expect {α : Type} (w : List (α × ℝ)) (f : α → ℝ) := (w.map fun a => a.2 * f a.1).sum
/-- Order the two terminals by label. The orientation bit swaps entry and exit. -/
def port {l : ℕ} (s : G.levelState l) (v : V G) (outgoing : Bool) : ℝ :=
  if G.degree G.free v = 0 then 1/2 else
  let first := ∀ u ∈ G.terminals (G.component G.free v), v ≤ u
  if decide first == ((s (G.comp v)).2 == outgoing) then 1 else 0
def y {l : ℕ} (s : G.levelState l) (x : Point G) (a : Arc G) : ℝ :=
  let (v,w) := G.arcEnds a
  if a.1 ∈ G.terminalLinks ∧ (s (G.comp w)).1.val = ((s (G.comp v)).1.val + 1) % l then
    2 * l * x a.1 * G.port s v true * G.port s w false else 0
def load {l : ℕ} (s : G.levelState l) (x : Point G) (C : Shore G) (outgoing : Bool) : ℝ :=
  ∑ a : Arc G, if (if outgoing then (G.arcEnds a).1 else (G.arcEnds a).2) ∈ C then G.y s x a else 0
def overload {l : ℕ} (s : G.levelState l) (x : Point G) : ℝ :=
  ∑ C ∈ G.components G.free, (max 0 (G.load s x C true - 1) + max 0 (G.load s x C false - 1))
def stateWord {l : ℕ} (s : G.levelState l) : Word :=
  (List.ofFn fun v => natWord (s (G.comp v)).1.val ++ [(s (G.comp v)).2]).flatten
def matching {l : ℕ} (s : G.levelState l) (x : Point G) (M : Arcs G) :=
  (∀ a ∈ M, 0 < G.y s x a) ∧ ∀ a ∈ M, ∀ b ∈ M, a ≠ b →
    G.comp (G.arcEnds a).1 ≠ G.comp (G.arcEnds b).1 ∧ G.comp (G.arcEnds a).2 ≠ G.comp (G.arcEnds b).2
def trimmed (M : Arcs G) (A : Edges G) :=
  A ⊆ M.image Prod.fst ∧ G.paths (G.free ∪ A) ∧
  ∀ e ∈ M.image Prod.fst \ A, G.joined (G.free ∪ A) (G.ends e).1 (G.ends e).2
abbrev Outcome (G : Graph) := Arcs G × Edges G
def outcomeWord (o : Outcome G) := G.arcsWord o.1 ++ setWord o.2
def pathBound (K : ℚ) (x : Point G) : ℝ :=
  G.k / (layers K : ℝ) + 3*G.slack x + G.internalPrice x +
    12*Real.sqrt (G.k * (layers K : ℝ) * G.delta x * G.z x)
def sparse (P X Y : Edges G) := Y ⊆ X ∧ Y.card ≤ 4 * (G.components P).card ∧
  ∀ e ∈ X \ Y, G.robust (P ∪ Y) (G.ends e).1 (G.ends e).2
def localLink (chains : Finset (Edges G)) (e : E G) :=
  ∃ C ∈ chains, G.degree C (G.ends e).1 > 0 ∧ G.degree C (G.ends e).2 > 0
def chainCover (P : Edges G) (chains : Finset (Edges G)) (t : ℕ) :=
  chains.biUnion id = P ∧ (∀ C ∈ chains, ∃ u v, u ≠ v ∧ G.terminal u ∧ G.terminal v ∧
    C = G.path P u v ∧ ((univ : Shore G).filter (fun w => G.terminal w ∧ G.onPath P C w)).card ≤ t+1) ∧
  (∀ C ∈ chains, ∀ D ∈ chains, C ≠ D → Disjoint C D) ∧
  chains.card ≤ (G.components P).card + 2*G.k/t
def residual (A : Edges G) := (G.links \ A).filter fun e => ¬ G.robust A (G.ends e).1 (G.ends e).2
def rho (K : ℚ) (x : Point G) : ℝ :=
  let t : ℝ := layers K
  1 + 6*K/t + 4*K/t + 22*K*G.slack x/G.z x + 6*K*G.internalPrice x/G.z x +
    72*K*Real.sqrt (t*G.delta x) + 2*Real.sqrt (2*K*(t+1)*G.delta x)

def odd (T : Edges G) : Shore G := univ.filter fun v => Odd (G.degree T v)
def backups (B T : Edges G) (a : E G → E G) :=
  G.tree T ∧ T ⊆ G.surplus.free ∪ B ∧ B ⊆ G.surplus.links ∧
  ∀ e ∈ T, a e ∈ (G.surplus.free ∪ B) \ T ∧ e ∈ G.route T (a e)
def temporary (B J : Edges G) := ∑ e ∈ J, if e ∈ B then 1 else G.c e
def cheapestJoin (B T J : Edges G) := G.odd J = G.odd T ∧
  ∀ J', G.odd J' = G.odd T → G.temporary B J ≤ G.temporary B J'
def surplusPair {N : Graph} (R : Reduction G.surplus N) (K : ℚ) (x : Point G) (y : Point N) :=
  G.half x ∧ N.cutFeasible y ∧ N.thinFeasible K y ∧
  N.z y ≤ (R.scale : ℝ) * G.surplus.spend x univ

/-- A full set of runs, with its actual chosen trees, families and purchases. -/
def completedRuns (K : ℚ) (x : Point G) (r : V G) (w : Mix (Pair G))
    (Q : Pair G → Edges G) (H : Pair G → Edges G) :=
  ∀ d ∈ w, ∃ U n, G.initial d.1 (Q d.1) r U ∧
    Greedy G K x (G.free ∪ Q d.1) U n (.inr (H d.1))
def bestBound (w : Mix (Pair G)) (Q H : Pair G → Edges G) (v : ℝ) :=
  (∀ d ∈ w, G.purchase (Q d.1 ∪ H d.1)) ∧ ∃ d ∈ w, (G.price (Q d.1 ∪ H d.1) : ℝ) ≤ v

/-- Quotient vertices are physical path components. Induced connectivity and
maximal blocks include the two-vertex bridge blocks. -/
abbrev Groups (G : Graph) := Finset (Shore G)
def adjacent (X : Edges G) (C D : Shore G) :=
  C ≠ D ∧ ∃ e ∈ X, ∃ b : Bool, (G.arcEnds (e,b)).1 ∈ C ∧ (G.arcEnds (e,b)).2 ∈ D
def qConnected (X : Edges G) (B : Groups G) :=
  ∀ S ⊆ B, S.Nonempty → S ≠ B → ∃ C ∈ S, ∃ D ∈ B \ S, G.adjacent X C D
def qBlockCore (X : Edges G) (B : Groups G) :=
  2 ≤ B.card ∧ G.qConnected X B ∧ ∀ C ∈ B, G.qConnected X (B.erase C)
def block (P X : Edges G) (B : Groups G) :=
  B ⊆ G.components P ∧ G.qBlockCore X B ∧
  ∀ D ⊆ G.components P, B ⊆ D → G.qBlockCore X D → B = D
def positions (X : Edges G) (v : Shore G) (B : Groups G) : Shore G :=
  univ.filter fun u => u ∈ v ∧ ∃ e ∈ X, ∃ b : Bool, (G.arcEnds (e,b)).1 = u ∧ (G.arcEnds (e,b)).2 ∈ B.biUnion id
def extremes (P X Y : Edges G) (v : Shore G) (B : Groups G) :=
  ∃ u ∈ G.positions Y v B, ∃ w ∈ G.positions Y v B,
    ∀ a ∈ G.positions X v B, a = u ∨ a = w ∨ G.onPath P (G.path P u w) a
def retained (P X Y : Edges G) := Y ⊆ X ∧ ∀ B, G.block P X B →
  G.qBlockCore Y B ∧ (∀ v ∈ B, G.extremes P X Y v (B.erase v)) ∧
  (B.card = 2 → 2 ≤ (X.filter (fun e => (G.ends e).1 ∈ B.biUnion id ∧
     (G.ends e).2 ∈ B.biUnion id)).card → 2 ≤ (Y.filter (fun e =>
     (G.ends e).1 ∈ B.biUnion id ∧ (G.ends e).2 ∈ B.biUnion id)).card)
def neighborGroup (P X : Edges G) (v : Shore G) (Z : Groups G) :=
  Z ⊆ (G.components P).erase v ∧ G.qConnected X Z ∧ (∃ u ∈ Z, G.adjacent X v u) ∧
  ∀ a ∈ Z, ∀ b ∈ (G.components P).erase v, G.adjacent X a b → b ∈ Z

/-- Step 2 retains links whose path intersections cover those of every nonlocal
same-path link on each chain. Longest prefix and suffix suffice. -/
def sameNonlocal (P : Edges G) (C : Finset (Edges G)) : Edges G :=
  (G.links \ (P ∪ G.exterior P)).filter fun e => ¬ G.localLink C e
def chainLinks (P : Edges G) (C : Finset (Edges G)) (B : Edges G) :=
  B ⊆ G.sameNonlocal P C ∧ B.card ≤ 2*C.card ∧
  ∀ e ∈ G.sameNonlocal P C, ∀ f ∈ G.route P e, ∃ b ∈ B, f ∈ G.route P b
def pathOutcome (P : Edges G) := G.free ⊆ P ∧ P \ G.free ⊆ G.terminalLinks ∧ G.paths P
def prepared (K : ℚ) (P A : Edges G) :=
  ∃ C Y B, G.chainCover P C (layers K) ∧ G.sparse P (G.exterior P) Y ∧ G.chainLinks P C B ∧ A = P ∪ Y ∪ B
def completesPath (K : ℚ) (P H : Edges G) :=
  ∃ A S, G.prepared K P A ∧ S ⊆ G.residual A ∧ G.feasible (A ∪ S) ∧ H = (A ∪ S) \ G.free

inductive Reply (G : Graph) where
  | base (r : Row G)
  | budget
  | thin (T : Edges G) (r : V G) (U : Finset (Edges G))
  | buy (H : Edges G)
def Reply.word : Reply G → Word
  | .base (.cut S) => natWord 0 ++ setWord S
  | .base (.lower e) => natWord 1 ++ natWord e.val
  | .base (.upper e) => natWord 2 ++ natWord e.val
  | .budget => natWord 3
  | .thin T r U => natWord 4 ++ setWord T ++ natWord r.val ++ familyWord U
  | .buy H => natWord 5 ++ setWord H
def Reply.correct (K : ℚ) (x : Point G) (B : ℚ) : Reply G → Prop
  | .base r => G.rowOK r ∧ ¬ G.rowHolds x r
  | .budget => B < G.z x
  | .thin T r U => G.treeFor T ∧ G.reference T r U ∧ ¬ G.thinRow K x T U
  | .buy H => G.purchase H ∧ (G.price H : ℝ) ≤ (2 - 4*sigma K) * (B : ℝ)

end Graph

/-- The two free labels are 0,1. Labels 2,3 are their backups and 4 spans the path. -/
def threeVertex : Graph where
  n := 3
  m := 5
  ends e := if e.val = 0 ∨ e.val = 2 then (0,1) else if e.val = 4 then (0,2) else (1,2)
  c e := if e.val < 2 then 0 else if e.val = 4 then 3/2 else 1
  nonneg e := by split <;> first | exact le_rfl | split <;> norm_num

end BoundedWeights
