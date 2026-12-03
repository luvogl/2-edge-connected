module

public import Model

/-! Comparator targets for bounded-weights-paper.tex. Each docstring gives the
source label. A submission imports Model and proves the same named statements.
The reference bodies are deliberately open. -/
public section
noncomputable section
open scoped BigOperators
open Finset
open Classical
attribute [local instance] propDecidable
set_option autoImplicit false
namespace BoundedWeights
open Graph

/-- thm:main. The LP value on the quotient is in scaled units. -/
theorem bounded_weights (K : ℚ) (hK : 1 ≤ K) :
    ∃ M : Machine, ∀ G : Graph, 2 ≤ G.n → G.feasible univ → G.bounded K →
      ∃ H, M.runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        (∃ N : Graph, ∃ R : Reduction G N, R.valid G ∧ N.normal K) ∧
        ∀ (N : Graph) (R : Reduction G N), R.valid G → N.normal K →
          (G.price H : ℝ) ≤ (2 - sigma K) * (N.lp K / R.scale) ∧
          N.lp K / R.scale ≤ G.opt := by sorry

/-- thm:surplus. The positive-surplus ratio is vacuous when all costs coincide. -/
theorem bounded_surpluses (K : ℚ) (hK : 1 ≤ K) :
    ∃ M : Machine, ∀ G : Graph, 2 ≤ G.n → G.feasible univ → (∀ e, 0 < G.c e) →
      G.surplus.bounded K → ∃ H, M.runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        (G.price H : ℝ) ≤ (2 - sigma K / 2) * G.opt := by sorry

/-- lem:normalize -/
theorem normalization :
    ∃ normalize lift : Machine, ∀ (K : ℚ) (G : Graph), 1 ≤ K → 2 ≤ G.n →
      G.feasible univ → G.bounded K → ∃ N : Graph, ∃ R : Reduction G N,
        normalize.runs (graphWord G) (R.word G) ∧ R.valid G ∧ N.normal K ∧
        N.opt = R.scale * G.opt ∧ ∀ A, N.purchase A →
          let H := R.liftEdges G A
          lift.runs (graphWord G ++ R.word G ++ setWord A) (setWord H) ∧
          G.feasible H ∧ R.scale * G.price H ≤ N.price A := by sorry

/-- lem:degree -/
theorem degree_accounting (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x) :
    let mass := ∑ e ∈ G.links, x e
    let demand := ∑ v : V G, (G.demand v : ℝ)
    let branch := ∑ v : V G, ((G.degree G.free v - 2 : ℕ) : ℝ)
    (∑ v : V G, ∑ e ∈ G.cut G.links {v}, x e) = 2*mass ∧ demand ≤ 2*mass ∧
      demand = 2*G.k + branch ∧ 0 ≤ G.slack x ∧ branch ≤ 2*G.slack x ∧
      1 ≤ G.k ∧ G.k ≤ mass ∧ mass ≤ G.z x ∧
      (∑ e ∈ G.links \ G.lo, x e) ≤ G.internalPrice x ∧
      G.slack x / G.z x ∈ Set.Icc (0:ℝ) 1 ∧ G.delta x ∈ Set.Icc (0:ℝ) 1 := by sorry

/-- lem:h. Writing the exact reduced rational as part of the output also
bounds its bit length by the machine's polynomial running time. -/
theorem thin_ratio (b : ℕ) (hb : 1 ≤ b) :
    ∃ M : Machine, ∀ (G : Graph) (T : Edges G) (r : V G) (U : Finset (Edges G)),
      G.treeFor T → G.reference T r U → ∃ C, G.eligible T b U C ∧
        G.ratio T U C = G.h T b U ∧ 0 < G.h T b U ∧ G.h T b U ≤ 1 ∧
        M.runs (graphWord G ++ setWord T ++ natWord r.val ++ familyWord U)
          (ratWord (G.h T b U) ++ familyWord C) := by sorry

/-- thm:decomposition (Traub–Zenklusen). The blocks partition the covering
shadows, and the exceptional up-links are charged by price. -/
theorem decomposition (G : Graph) (K : ℚ) (hK : 1 ≤ K) (T : Edges G) (r : V G)
    (U W : Finset (Edges G)) (ht : G.treeFor T) (hu : G.reference T r U)
    (hw : ∀ P ∈ W, G.shadow T P) (hc : G.covers T W) :
    ∃ blocks : Finset (Finset (Edges G)), blocks.biUnion id = W ∧
      (∀ C ∈ blocks, C.Nonempty ∧ G.thin T (thinness K) C) ∧
      (∀ C ∈ blocks, ∀ D ∈ blocks, C ≠ D → Disjoint C D) ∧
      G.familyPrice T (U \ blocks.biUnion (G.drop U)) ≤ eta K * G.familyPrice T U := by sorry

/-- lem:validity -/
theorem thin_price_valid (G : Graph) (K : ℚ) (hK : 1 ≤ K) (H : Edges G) (hH : G.purchase H) :
    G.thinFeasible K (G.incidence H) := by sorry

/-- ex:three. The long link drops both unit-priced backups. -/
theorem three_vertex_price (K : ℚ) (hK : 3/2 ≤ K) :
    let G := threeVertex
    let T := G.free
    let U : Finset (Edges threeVertex) := {{(0 : Fin 5)}, {(1 : Fin 5)}}
    G.treeFor T ∧ G.reference T (0 : Fin 3) U ∧ G.familyPrice T U = 2 ∧ G.h T (thinness K) U = 3/4 ∧
    ∀ x, G.thinRow K x T U ↔ ((1-eta K)*2*(3/4) : ℚ) ≤ G.spend x (G.links \ T) := by sorry

/-- rem:orig-coords. State the extension of each integral solution and the
rounding guarantee against every feasible coupled pair in the original units. -/
theorem original_coordinates (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine,
    ∀ (G N : Graph) (R : Reduction G N), 2 ≤ G.n → G.feasible univ → G.bounded K →
      R.valid G → N.normal K →
      let coupled := fun (x : Point G) (y : Point N) =>
        G.allVariableGraph.half x ∧ N.cutFeasible y ∧ N.thinFeasible K y ∧
          N.z y ≤ R.scale * G.spend x univ
      (∀ A, G.feasible A → ∃ y, coupled (G.incidence A) y) ∧
      ∃ H, M.runs (graphWord G) (setWord H) ∧ G.feasible H ∧
        ∀ x y, coupled x y → (G.price H : ℝ) ≤ (2-sigma K)*G.spend x univ := by sorry

/-- lem:packing. Each entry explicitly lists both directed trees. -/
theorem arborescence_packing :
    ∃ M : Machine, ∀ (G : Graph) (K : ℚ) (x : Guide G) (r : V G), G.context K (realPoint x) →
      ∃ w, G.packing (realPoint x) r w ∧ mean w G.arcPrice ≤ 2*G.z (realPoint x) ∧
        M.runs (graphWord G ++ guideWord x ++ natWord r.val) (mixWord G.pairWord w) := by sorry

/-- lem:initial-cover -/
theorem initial_reference :
    ∃ M : Machine, ∀ (G : Graph) (K : ℚ) (r : V G) (D : Pair G) (Q : Edges G),
      1 ≤ K → 2 ≤ G.n → G.normal K → G.packedPair r D → G.connects D Q →
      ∃ U, G.initial D Q r U ∧
        M.runs (graphWord G ++ natWord r.val ++ G.pairWord D ++ setWord Q) (familyWord U) := by sorry

/-- lem:greedy. All tie choices are covered. Both exhaustion and a violated
row are terminal outcomes of the execution relation. -/
theorem relative_greedy (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (D : Pair G) (Q : Edges G) (U : Finset (Edges G))
    (hD : G.packedPair r D) (hQ : G.connects D Q) (hU : G.initial D Q r U) :
    let T := G.free ∪ Q
    (∃ n out, Greedy G K x T U n out) ∧ ∀ n out, Greedy G K x T U n out →
      n ≤ G.n-1 ∧ match out with
      | .inl W => G.reference T r W ∧ ¬ G.thinRow K x T W
      | .inr H => G.purchase (Q ∪ H) ∧ (G.price H : ℝ) ≤
          phi ((G.z x - G.spend x Q)/(1-eta K)) (G.familyPrice T U) := by sorry

/-- lem:Phi. Jensen's inequality is stated in two coordinates. -/
theorem phi_properties :
    (∀ a b v w t : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ v → 0 ≤ w → t ∈ Set.Icc 0 1 →
      t*phi a v + (1-t)*phi b w ≤ phi (t*a+(1-t)*b) (t*v+(1-t)*w)) ∧
    (∀ a b v w : ℝ, 0 ≤ a → a ≤ b → 0 ≤ v → v ≤ w → phi a v ≤ phi b w) ∧
    (∀ a w : ℝ, 0 < a → 0 ≤ w → a+w-phi a (a+w) = w-a*Real.log (1+w/a)) ∧
    (∀ a b w u : ℝ, 0 < a → a ≤ b → 0 ≤ w → w ≤ u →
      b+w-phi b (b+w) ≤ a+u-phi a (a+u)) ∧
    (∀ a v ε : ℝ, 0 ≤ a → 0 ≤ v → ε ∈ Set.Icc 0 (1/2) →
      phi (a/(1-ε)) v ≤ phi a v + 2*ε*v/Real.exp 1) := by sorry

section Packing
variable (G : Graph) (K : ℚ) (x : Point G) (hx : G.context K x)
    (r : V G) (w : Mix (Pair G)) (hw : G.packing x r w) (Q : Pair G → Edges G)
include hx hw

/-- cor:packing-branch. A rejected run identifies its violated thin row.
Every complete collection of tie choices satisfies the same Jensen bound. -/
theorem packing_branch (hc : ∀ d ∈ w, G.connects d.1 (Q d.1)) :
    let R := mean w fun D => G.price (Q D)
    let J := mean w fun D => G.spend x (Q D)
    let bound := R + phi ((G.z x-J)/(1-eta K)) (2*G.z x-R)
    ((∃ d ∈ w, ∃ U W n, G.initial d.1 (Q d.1) r U ∧
        Greedy G K x (G.free ∪ Q d.1) U n (.inl W) ∧ ¬ G.thinRow K x (G.free ∪ Q d.1) W) ∨
      ∃ H, G.completedRuns K x r w Q H) ∧
    ∀ H, G.completedRuns K x r w Q H → G.bestBound w Q H bound := by sorry

/-- lem:unit-discount -/
theorem unit_discount (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e-1)) :
    mean w (fun D => G.price (Q D)) ≤ G.z x - G.slack x - 1 := by sorry

/-- lem:frac-discount -/
theorem fractional_discount (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e*(1-x e))) :
    let R := mean w fun D => G.price (Q D)
    let J := mean w fun D => G.spend x (Q D)
    let disc := ∑ e ∈ G.lo, G.c e*x e*(1-x e)
    R-J ≤ disc ∧ disc = (1-G.delta x)*G.z x := by sorry

/-- lem:savings -/
theorem packing_savings (s : ℝ) (H : Pair G → Edges G) (hr : G.completedRuns K x r w Q H)
    (rule : (s = G.slack x/G.z x ∧ ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e-1)) ∨
      (s = G.delta x ∧ ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => G.c e*(1-x e)))) :
    G.bestBound w Q H ((2-saving s+2*eta K)*G.z x) := by sorry

/-- cor:packing-margin -/
theorem packing_margin (large : (gamma K : ℝ) ≤ G.slack x/G.z x ∨ (gamma K : ℝ) ≤ G.delta x)
    (hq : ∀ d ∈ w, G.minimumTree d.1 (Q d.1) (fun e => if (gamma K : ℝ) ≤ G.slack x/G.z x
      then G.c e-1 else G.c e*(1-x e))) :
    (∃ d ∈ w, ∃ U W n, G.initial d.1 (Q d.1) r U ∧
      Greedy G K x (G.free ∪ Q d.1) U n (.inl W) ∧ ¬ G.thinRow K x (G.free ∪ Q d.1) W) ∨
    ∃ H, G.completedRuns K x r w Q H ∧ G.bestBound w Q H ((2-4*sigma K)*G.z x) := by sorry
end Packing

/-- lem:path-reduction -/
theorem path_reduction : ∃ M : Machine, ∀ (G : Graph) (K : ℚ) (g : Guide G),
    let x := realPoint g
    G.context K x → G.slack x/G.z x < gamma K → G.delta x < gamma K →
    ∃ R ⊆ G.free, M.runs (graphWord G ++ guideWord g) (setWord R) ∧ (R.card : ℝ) ≤ 2*G.slack x ∧
      let N := G.promote R
      let y := G.extend R x
      N.pathContext K y ∧ N.k = G.k + R.card ∧ N.z y = G.z x + R.card ∧
      N.z y ≤ (1+2*gamma K)*G.z x ∧ N.slack y = G.slack x ∧
      ∀ H, N.purchase H → G.purchase (H ∩ G.links) ∧ G.price (H ∩ G.links) ≤ N.price H := by sorry

/-- lem:terminal-links -/
theorem terminal_links (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x) :
    let excess := fun v => (∑ e ∈ G.cut G.links {v}, x e) - G.demand v
    (∑ v, excess v) = 2*G.slack x ∧ (∀ v, 0 ≤ excess v) ∧
    G.k - G.slack x - G.internalPrice x ≤ ∑ e ∈ G.terminalLinks, x e ∧
    ∀ C ∈ G.components G.free, ∀ D ∈ G.components G.free, C ≠ D →
      (G.terminalLinks.filter (fun e => ((G.ends e).1 ∈ C ∧ (G.ends e).2 ∈ D) ∨
        ((G.ends e).2 ∈ C ∧ (G.ends e).1 ∈ D))).card ≤ 8 := by sorry

section Layers
variable (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (G.levelState (layers K) × ℝ)) (hw : G.admissible w)
include hx hw

/-- lem:unbiased -/
theorem unbiased :
    (∀ e ∈ G.terminalLinks, ∀ b : Bool, expect w (fun s => G.y s x (e,b)) = x e/2) ∧
    (∀ s : G.levelState (layers K), ∀ e, ¬ (0 < G.y s x (e,true) ∧ 0 < G.y s x (e,false))) ∧
    expect w (fun s => ∑ a : Arc G, G.y s x a) = (∑ e ∈ G.terminalLinks, x e) ∧
    expect w (fun s => ∑ a : Arc G, G.c a.1 * G.y s x a) ≤ G.spend x G.terminalLinks ∧
    G.spend x G.terminalLinks ≤ G.z x := by sorry

/-- lem:overload -/
theorem overload_bound :
    expect w (fun s => G.overload s x) ≤ 2*G.slack x + 12*Real.sqrt (G.k*(layers K : ℝ)*G.delta x*G.z x) := by sorry
end Layers

/-- lem:path-forest. The conditional list is computed from the state alone.
The same lists work under every admissible law. -/
theorem layered_path_forest (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine,
    ∀ (G : Graph) (g : Guide G), let x := realPoint g
    G.pathContext K x → ∃ L : G.levelState (layers K) → Mix (Outcome G),
      (∀ s, distribution (L s) ∧ M.runs (graphWord G ++ guideWord g ++ G.stateWord s)
          (mixWord G.outcomeWord (L s)) ∧
        ∀ o ∈ L s, G.matching s x o.1.1 ∧ G.trimmed o.1.1 o.1.2 ∧ G.pathOutcome (G.free ∪ o.1.2)) ∧
      ∀ w, G.admissible w →
        expect w (fun s => mean (L s) (fun o => G.price o.2)) ≤ G.z x ∧
        expect w (fun s => mean (L s) (fun o => (G.components (G.free ∪ o.2)).card)) ≤ G.pathBound K x := by sorry

/-- lem:sparse -/
theorem sparse_links : ∃ M : Machine, ∀ (G : Graph) (P X : Edges G),
    G.paths P → X ⊆ G.exterior P → ∃ Y, M.runs (graphWord G ++ setWord P ++ setWord X) (setWord Y) ∧
      G.retained P X Y ∧ G.sparse P X Y := by sorry

section Preservation
variable (G : Graph) (P X Y : Edges G) (hp : G.paths P) (hx : X ⊆ G.exterior P) (hy : G.retained P X Y)
include hp hx hy

/-- cl:groups -/
theorem neighbor_groups (v : Shore G) (hv : v ∈ G.components P) (Z : Groups G) (hz : G.neighborGroup P X v Z) :
    (∃ B, G.block P X B ∧ v ∈ B ∧ ∀ u, G.adjacent X v u → u ∈ G.components P → (u ∈ Z ↔ u ∈ B)) ∧
    G.qConnected Y Z ∧ G.extremes P X Y v Z := by sorry

/-- cl:path-edges -/
theorem path_bridges (f : E G) (hf : f ∈ P) : G.bridge (P ∪ Y) f ↔ G.bridge (P ∪ X) f := by sorry

/-- cl:link-bridges -/
theorem link_bridges :
    (∀ e ∈ Y, G.bridge (P ∪ Y) e ↔ G.bridge (P ∪ X) e) ∧
    ∀ e ∈ X, G.bridge (P ∪ X) e → e ∈ Y := by sorry
end Preservation

/-- lem:chains -/
theorem chains (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (P : Edges G) (hp : G.pathOutcome P) :
    (∃ C, G.chainCover P C (layers K)) ∧
    ∀ C, G.chainCover P C (layers K) → (∃ B, G.chainLinks P C B) ∧
      ∀ Y B, G.sparse P (G.exterior P) Y → G.chainLinks P C B →
        let A := P ∪ Y ∪ B
        ∀ e ∈ G.links, ¬ G.localLink C e → G.robust A (G.ends e).1 (G.ends e).2 := by sorry

/-- lem:residual -/
theorem residual_price (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (P A : Edges G) (hp : G.pathOutcome P) (ha : G.prepared K P A) :
    G.spend x (G.residual A) ≤ 2*K*G.slack x +
      Real.sqrt (2*K*G.k*((layers K : ℝ)+1)*G.delta x*G.z x) := by sorry

/-- lem:residual-completion -/
theorem residual_completion : ∃ M : Machine, ∀ (G : Graph) (K : ℚ) (g : Guide G) (P A : Edges G),
    G.pathContext K (realPoint g) → G.pathOutcome P → G.prepared K P A →
    ∃ H ⊆ G.residual A, M.runs (graphWord G ++ guideWord g ++ setWord A) (setWord H) ∧
      (G.price H : ℝ) ≤ 2*G.spend (realPoint g) (G.residual A) ∧ G.feasible (A ∪ H) := by sorry

/-- lem:path-branch. Integrate over the joint outcomes of states and matchings.
The last inequality uses the pre-reduction price, as in lem:path-reduction. -/
theorem path_branch (G : Graph) (K : ℚ) (x : Point G) (hx : G.pathContext K x)
    (w : List (Edges G × ℝ)) (hw : (∀ a ∈ w, 0 ≤ a.2 ∧ G.pathOutcome (G.free ∪ a.1) ∧ a.1 ⊆ G.terminalLinks) ∧
      (w.map Prod.snd).sum = 1) (hc : expect w (fun A => G.price A) ≤ G.z x)
    (hp : expect w (fun A => (G.components (G.free ∪ A)).card) ≤ G.pathBound K x) :
    ∃ H : Edges G → Edges G, (∀ a ∈ w, G.completesPath K (G.free ∪ a.1) (H a.1) ∧ G.purchase (H a.1)) ∧
      expect w (fun A => G.price (H A)) ≤ G.rho K x * G.z x ∧ G.rho K x < 130/100 ∧
      ∀ z₀ : ℝ, 0 < z₀ → G.z x ≤ (1+2*gamma K)*z₀ → expect w (fun A => G.price (H A)) < 1301/1000*z₀ := by sorry

/-- lem:derand. The uniform list can contain repeated assignments. -/
theorem three_wise_states (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine, ∀ G : Graph,
    let l := layers K
    let q := nextPower (max G.k (2*l))
    ∃ S : List (G.levelState l), S.length = q^3 ∧
      M.runs (graphWord G) (listWord G.stateWord S) ∧
      G.admissible (S.map fun s => (s, 1/(S.length : ℝ))) := by sorry

/-- lem:oracle. A separating answer carries the violated row's index. -/
theorem rounding_oracle (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine,
    ∀ (G : Graph) (g : Guide G) (B : ℚ), 2 ≤ G.n → G.normal K → G.feasible univ → 1 ≤ B →
      ∃ a : Reply G, M.runs (graphWord G ++ guideWord g ++ ratWord B) (a.word G) ∧
        a.correct G K (realPoint g) B := by sorry

/-- rem:weaker-lp. The bound also holds after dropping the Half-CG rows. -/
theorem weaker_relaxation (K : ℚ) (hK : 1 ≤ K) : ∃ M : Machine, ∀ G : Graph,
    2 ≤ G.n → G.normal K → G.feasible univ → ∃ H, M.runs (graphWord G) (setWord H) ∧
      G.purchase H ∧ (G.price H : ℝ) ≤ (2-sigma K)*G.weakLp K ∧ G.weakLp K ≤ G.lp K := by sorry

/-- lem:surplus-lp. Normalizing the nonzero surpluses may change their units.
surplusPair includes the corresponding scale in the coupling constraint. -/
theorem surplus_lp_bound (G N : Graph) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ G.n)
    (hf : G.feasible univ) (hm : G.minCost = 1) (R : Reduction G.surplus N)
    (hr : R.valid G.surplus) (hN : N.normal K) :
    let costs : Set ℝ := {z | ∃ x y, G.surplusPair R K x y ∧ G.z x = z}
    ∃ z, IsLeast costs z ∧ z ≤ G.opt := by sorry

/-- lem:cand1. The baseline cost has been scaled to one. -/
theorem tree_plus_backups (G : Graph) (hn : 2 ≤ G.n) (hm : G.minCost = 1)
    (B T : Edges G) (a : E G → E G) (ht : G.backups B T a) :
    let H := T ∪ T.image a
    G.feasible H ∧ G.price H ≤ 2*((G.n:ℚ)-1) + G.surplus.price B := by sorry

/-- lem:cand2. Join minimality uses the temporary prices and the conclusion
uses the original prices. -/
theorem tree_plus_join (G N : Graph) (K : ℚ) (hK : 1 ≤ K) (hn : 2 ≤ G.n)
    (hm : G.minCost = 1) (R : Reduction G.surplus N) (hr : R.valid G.surplus) (hN : N.normal K)
    (x : Point G) (y : Point N) (hxy : G.surplusPair R K x y)
    (B T J : Edges G) (a : E G → E G) (ht : G.backups B T a) (hj : G.cheapestJoin B T J) :
    let H := T ∪ (J \ T) ∪ (J ∩ T).image a
    G.feasible H ∧ (G.price H : ℝ) ≤ (G.n:ℝ)-1 + G.z x/2 + G.surplus.price B := by sorry

end BoundedWeights
