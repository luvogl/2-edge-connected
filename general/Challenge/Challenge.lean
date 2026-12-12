module

public import Model

/-! Comparator targets for weighted-2ecss-paper.tex, in paper order.
Each docstring gives the source label. Reference proofs are left open.
Algorithmic inputs use rational coordinates. Pure inequalities also apply
to real points.

From `general/`, build these statements with `lake build Challenge`.
A proof submission in `Solution.lean` should import `Model` and provide
the same fully qualified declarations. Run `lake comparator` to check it. -/
public section
noncomputable section
open scoped BigOperators
open Finset
open Classical
attribute [local instance] propDecidable
set_option autoImplicit false
namespace WeightedECSS
open Graph

/-! ## Main results -/

/-- thm:main. A generator for (H) exists. For every such fixed generator,
one algorithm works on all inputs, using the benchmark on the free-block quotient. -/
theorem weighted_ecss :
    0 < epsilon kappa ∧ epsilon kappa < 2 ∧
    (∃ assembly : Machine, assembles assembly qGrid largeL) ∧
    ∀ assembly : Machine, assembles assembly qGrid largeL →
      ∃ M : Machine, ∀ G : Graph, 1 ≤ G.n → G.feasible univ →
        ∃ H, M.runs (graphWord G) (setWord H) ∧ G.integral H ∧
          (∃ N : Graph, ∃ R : Reduction G N, R.valid G ∧ N.normal) ∧
          ∀ (N : Graph) (R : Reduction G N), R.valid G → N.normal →
            (G.price H : ℝ) ≤ (2 - (epsilon kappa : ℝ)) * N.zDiamond assembly ∧
            (2 - (epsilon kappa : ℝ)) * N.zDiamond assembly ≤
              (2 - (epsilon kappa : ℝ)) * G.opt := by sorry

/-- thm:reduce. The repriced objective and the tree test use the same guide. -/
theorem repricing (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g
      G.context x →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*z) ∨
        (∃ w, M.runs input (true :: false :: w) ∧ G.thinViolation h x w) ∨
        ∃ d, M.runs input (true :: true :: guideWord d) ∧ G.admissible d ∧
          (1 - (h : ℝ))*z < G.mst d ∧ G.dot d x ≤ (1 + 2*(h : ℝ))*z := by sorry

/-- thm:nearmst. The bound (P) uses admissible prices on both sides. -/
theorem near_mst (assembly : Machine) (ha : assembles assembly qGrid largeL) :
    ∃ M : Machine, ∀ (G : Graph) (g d : Guide G),
      let x := realPoint g
      let input := graphWord G ++ guideWord g ++ guideWord d
      2 ≤ G.n → G.normal → G.feasible univ → G.ordinary x → G.admissible d →
        (∃ w, M.runs input (true :: w) ∧ G.separatesDiamond assembly x w) ∨
        ∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.cost d H : ℝ) ≤ (2 - (gain : ℝ))*G.dot d x +
            cStar*(G.dot d x - G.mst d) := by sorry

/-! ## Normalization and the relaxation -/

/-- lem:normalize. Contract the robust free components and discard exactly
the loops. Restoring free labels lifts purchases at unchanged cost. -/
theorem normalization :
    ∃ normalize lift : Machine, ∀ G : Graph, 1 ≤ G.n → G.feasible univ →
      ∃ N : Graph, ∃ R : Reduction G N, normalize.runs (graphWord G) (R.word G) ∧
        R.valid G ∧ N.normal ∧ N.feasible univ ∧ N.opt = G.opt ∧ N.z₀ = G.z₀ ∧
        N.mst N.c = G.mst G.c ∧ ∀ A, N.feasible A →
          let H := R.liftEdges G A
          lift.runs (graphWord G ++ R.word G ++ setWord A) (setWord H) ∧
          G.integral H ∧ G.price H = N.price A := by sorry

/-- lem:mstbound. There is no admissibility restriction on the prices. -/
theorem spanning_tree_bound (G : Graph) (x : Point G) (hx : G.ordinary x)
    (d : Point G) (hd : ∀ e, 0 ≤ d e) :
    ∃ T, G.tree T ∧ (∀ S, G.tree S → G.mass d T ≤ G.mass d S) ∧
      G.mass d T ≤ ∑ e, d e * x e := by sorry

/-- lem:commonbase. The first matroid uses both orientations as distinct
undirected labels. The hull allows arbitrary real convex coefficients. -/
theorem common_bases (G : Graph) (hf : G.feasible univ) (r : V G) :
    (∀ D, G.packing r D ↔ G.baseOf G.twoForests D ∧ G.baseOf (G.headIndependent r) D) ∧
    ∀ y, G.packingHull r y ↔
      (∀ a, y a ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v, (∑ a ∈ G.heads v, y a) = if v = r then 0 else 2) ∧
      ∀ S : Shore G, S.Nonempty → (∑ a ∈ G.insideArcs S, y a) ≤ 2*((S.card : ℝ)-1) := by sorry

/-- lem:packing. The polynomial output explicitly lists each packing and
its probability. Both orientations have the same physical capacity. -/
theorem dominated_marginals :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (r : V G), G.ordinary (realPoint g) →
      ∃ w, M.runs (graphWord G ++ guideWord g ++ natWord r.val) (mixWord G.arcsWord w) ∧
        G.dominated (realPoint g) r w ∧ mean w G.arcPrice ≤ 2*G.z (realPoint g) := by sorry

/-- lem:thinvalid. The left side of (I) counts the entire purchase. -/
theorem thin_price_valid (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100)
    (G : Graph) (T : Edges G) (r : V G) (U : Finset (Edges G)) (H : Edges G)
    (ht : G.treeFor T) (hu : G.reference T r U) (hf : G.integral H) :
    ((1-alpha h)*G.familyPrice T U*G.h T (thinness h) U : ℚ) ≤ G.z (G.incidence H) := by sorry

/-- lem:cheap. A rejection includes the tree, root and surviving up-links. -/
theorem cheap_tree_test (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (r : V G) (D : Arcs G) (R T : Edges G) (u : ℚ),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g ++ natWord r.val ++ G.arcsWord D ++
        setWord R ++ setWord T ++ ratWord u
      G.context x → G.packing r D → G.treeFor T → T ⊆ G.proj D ∪ R ∪ G.free →
      smallA h ≤ u → u ≤ 1/2 → (G.price T : ℝ) ≤ (1 - (u : ℝ))*z →
      G.arcPrice D + G.price R ≤ (2 + (u : ℝ)^2/100)*z →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (u : ℝ)^2/100)*z) ∨
        ∃ w, M.runs input (true :: w) ∧ G.thinViolation h x w := by sorry

/-- lem:validity. Every integral purchase with free edges installed is in
the relaxation. Both fractional minima are attained. -/
theorem relaxation_valid (assembly : Machine) (ha : assembles assembly qGrid largeL)
    (G : Graph) (hn : 1 ≤ G.n) (hG : G.normal) (hf : G.feasible univ) :
    (∀ H, G.integral H → G.diamond assembly (G.incidence H)) ∧
    (∃ x, G.ordinary x ∧ G.z x = G.z₀) ∧
    (∃ x, G.diamond assembly x ∧ G.z x = G.zDiamond assembly) ∧
    G.mst G.c ≤ G.z₀ ∧ G.z₀ ≤ G.zDiamond assembly ∧ G.zDiamond assembly ≤ G.opt := by sorry

/-! ## Exchanges and repricing -/

/-- lem:defect. The integral is evaluated on the intervals between input prices. -/
theorem rank_defect (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ G.defect D t) ∧
    G.priceIntegral (G.defect D) = G.arcPrice D - 2*G.packingMST D := by sorry

/-- lem:rank. One set works for all neighbors at this threshold. -/
theorem simultaneous_rank (G : Graph) (r : V G) (D : Arcs G) (hD : G.packing r D) (t : ℝ) :
    ∃ K ⊆ G.cheapArcs D t, (K.card : ℝ) ≤ G.defect D t ∧
      ∀ N, G.neighbor r D N →
        G.graphicRank (G.cheapArcs D t ∪ G.cheapArcs N t) - G.graphicRank (G.cheapArcs N t) ≤
          (K \ N).card := by sorry

/-- lem:directions. The list records the neighbors and their rational coefficients. -/
theorem adjacent_moves :
    ∃ M : Machine, ∀ (G : Graph) (r : V G) (D Y : Arcs G), G.packing r D → G.packing r Y →
      ∃ l : Mix (Arcs G),
        M.runs (graphWord G ++ natWord r.val ++ G.arcsWord D ++ G.arcsWord Y) (mixWord G.arcsWord l) ∧
        (∀ b ∈ l, G.neighbor r D b.1 ∧ 0 ≤ b.2) ∧
        (∀ e, G.arcIndicator Y e - G.arcIndicator D e =
          mean l (fun N => G.arcIndicator N e - G.arcIndicator D e)) ∧
        (l.map Prod.snd).sum ≤ ((Y \ D).card : ℚ) ∧ (Y \ D).card ≤ 2*(G.n-1) := by sorry

/-- lem:terminalD. The potential upper bound is the only search invariant
needed for this test, so it applies in particular at termination. -/
theorem terminal_packing (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (r : V G) (D : Arcs G),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g ++ natWord r.val ++ G.arcsWord D
      G.context x → G.packing r D → G.potential h D ≤ (2 + (nu h : ℝ))*z →
        ((1 - (smallA h : ℝ))*z < G.packingMST D ∧ G.packingMST D ≤ 101/100*z ∧
          G.arcPrice D ≤ (2 + (epsilon h : ℝ))*z ∧
          G.arcPrice D - 2*G.packingMST D ≤ 3*(smallA h : ℝ)*z) ∨
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*z) ∨
        ∃ v, M.runs input (true :: v) ∧ G.thinViolation h x v := by sorry

/-- lem:twoest. The weighted sums use the original move coefficients. -/
theorem adjacent_estimates (G : Graph) (r : V G) (D Y : Arcs G) (l : Mix (Arcs G))
    (hD : G.packing r D) (hY : G.packing r Y) (hl : G.moveList r D Y l) :
    mean l (G.mstLoss D) ≤ G.arcPrice D - 2*G.packingMST D ∧
    G.mstGain D Y ≤ mean l (G.mstGain D) := by sorry

/-- lem:mean -/
theorem integrated_comparison (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D) :
    mean w (G.mstGain D) ≤ 5*(smallA h : ℝ)*G.z x ∧
    mean w (G.mstLoss D) ≤ 6*(smallA h : ℝ)*G.z x ∧
    mean w (fun Y => G.priceIntegral (G.defect Y)) ≤ 12*(smallA h : ℝ)*G.z x := by sorry

/-- lem:bad -/
theorem few_bad_parts (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D) (γ : ℝ) (hγ : 0 < γ) :
    (∀ t : ℝ, ∀ Y : Arcs G, (G.touched D Y t).card ≤
      2*((G.priceParts D t).card - (G.priceParts (D ∪ Y) t).card)) ∧
    G.priceIntegral (fun t => (G.badParts D w γ t).card) ≤ 2/γ * mean w (G.mstGain D) ∧
    2/γ * mean w (G.mstGain D) ≤ 10*(smallA h : ℝ)/γ * G.z x := by sorry

/-- lem:scan. Deleting any active label disconnects its ends even with the
entire low-price part of the packing present. This tests the quotient forest. -/
theorem scan_invariants (G : Graph) (D : Arcs G) (A : Edges G) (U : E G → ℝ)
    (R : Edges G) (hs : G.scan D A U R) :
    (∀ e ∈ A, G.joined ((G.proj D ∪ R).filter fun f => (G.c f : ℝ) ≤ U e)
      (G.ends e).1 (G.ends e).2) ∧
    ∀ t : ℝ, ∀ e ∈ G.active U R t,
      ¬ G.joined (G.proj (G.cheapArcs D t) ∪ (G.active U R t).erase e)
        (G.ends e).1 (G.ends e).2 := by sorry

/-- lem:scans. Every choice of tie order satisfies the price bounds. -/
theorem scan_cost (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D) :
    (∃ R, G.allScans h D w R) ∧ ∀ R, G.allScans h D w R →
      let m := mSteps h
      let z := G.z x
      let b := (101/100 / stepRatio h m + 20*m*(smallA h : ℝ)/theta h)*z
      let b' := (404/100000 + 2/1000)*(h : ℝ)^2*z
      stepRatio h m * G.price (R m) ≤ G.packingMST D ∧
      (∀ j < m, (G.price (R j) : ℝ) ≤ 20*(smallA h : ℝ)*z/theta h) ∧
      (G.price (G.extraLabels h R) : ℝ) ≤ b ∧ b ≤ b' ∧ b' < 7/1000*(h : ℝ)^2*z := by sorry

/-- lem:exception. The tree is minimum in the enlarged graph, including
the installed free forest. -/
theorem above_ratio (G : Graph) (h : ℚ) (x : Point G) (r : V G)
    (w : Mix (Arcs G)) (D : Arcs G) (hs : G.atStop h x r w D)
    (R : ℕ → Edges G) (hR : G.allScans h D w R)
    (T : Edges G) (ht : G.treeFor T) (hi : T ⊆ G.proj D ∪ G.extraLabels h R)
    (hm : ∀ S ⊆ G.proj D ∪ G.extraLabels h R, G.tree S → G.price T ≤ G.price S)
    (hc : (1 - (h : ℝ))*G.z x < G.price T) :
    ∀ j < mSteps h, stepRatio h j * G.spend x (G.ratioExcess h T j) ≤
      (404/100*(theta h : ℝ) + 88*(smallA h : ℝ) + 49*stepRatio h j*smallA h)*G.z x := by sorry

/-- prop:reduce. The algorithm also handles the zero objective case. -/
theorem single_guide_reduction (h : ℚ) (hh : 0 < h) (hh' : h ≤ 1/100) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G),
      let x := realPoint g
      let z := G.z x
      let input := graphWord G ++ guideWord g
      1 ≤ G.n → G.normal → G.feasible univ → G.ordinary x →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon h : ℝ))*z) ∨
        (∃ w, M.runs input (true :: false :: w) ∧ G.thinViolation h x w) ∨
        ∃ d, M.runs input (true :: true :: guideWord d) ∧ G.admissible d ∧
          (1 - (h : ℝ))*z < G.mst d ∧ G.dot d x ≤ (1 + 2*(h : ℝ))*z := by sorry

/-! ## Ascending through narrow price bands -/

/-- prop:ascend. Both outputs use the prices of the current call. A separating
answer identifies the terminal history and the violated demand or odd row. -/
theorem ascending_purchase : ∃ choose ascend : Machine, ∀ (G : Graph) (g d : Guide G),
    let x := realPoint g
    let input := graphWord G ++ guideWord g ++ guideWord d
    G.context x → G.admissible d →
    (∃ p : Grid, G.grid d p ∧ choose.runs input p.word ∧
      G.excessD d p x ≤ 10^41 * (G.dot d x - G.mst d)) ∧
    ∀ p : Grid, G.grid d p →
      (∃ T w, G.hist d p T ∧ G.violates T x w ∧ ascend.runs (input ++ p.word) (false :: w)) ∨
      ∃ H, G.integral H ∧ ascend.runs (input ++ p.word) (true :: setWord H) ∧
        (G.cost d H : ℝ) ≤ 2 * G.gridWeight d p - beta / 3 * G.largeWeight d p +
          G.dot d x / 10^58 + 10^33 * G.excessD d p x / rho := by sorry

/-- lem:grid. The weight estimate applies to every phase, including those
between the finitely many candidate breakpoints. -/
theorem grid_choice :
    (∃ M : Machine, ∀ (G : Graph) (g d : Guide G), G.context (realPoint g) → G.admissible d →
      ∃ p : Grid, G.grid d p ∧ M.runs (graphWord G ++ guideWord g ++ guideWord d) p.word ∧
        G.excessD d p (realPoint g) ≤ 10^41 * (G.dot d (realPoint g) - G.mst d)) ∧
    ∀ (G : Graph) (x : Point G) (d : Guide G) (p : Grid),
      G.context x → G.admissible d → G.bands d p → G.gridWeight d p ≤ qGrid * G.dot d x := by sorry

/-- lem:accounting -/
theorem merger_accounting (G : Graph) (a : Climb G) (ha : a.valid) (i : ℕ) (hi : i < a.p.count) :
    (∑ v ∈ a.parts i, a.account i v) ≤ G.bandExcess a.d a.p a.x i ∧
    (∑ C ∈ a.parts (i+1), a.account (i+1) C) ≤ G.bandExcess a.d a.p a.x (i+1) ∧
    ∀ C ∈ a.parts (i+1), 2 ≤ (a.kids i C).card →
      (a.kids i C).card + (∑ v ∈ a.kids i C, G.halfSlack a.x v) -
        G.mass a.x (G.cut univ C)/2 - a.insideMass (i+1) C ≤ G.mass a.x (a.external i C) := by sorry

/-- lem:eligible -/
theorem eligible_children (G : Graph) (a : Climb G) (ha : a.valid) (i : ℕ) (hi : i < a.p.count)
    (C : Shore G) (hc : a.large i C) :
    (((a.kids i C).filter fun v => ¬ a.eligibleChild i v).card : ℝ) ≤ 41 * a.F i C := by sorry

/-- lem:shift. The slack is taken on a proper old component v. -/
theorem shift_certificate (G : Graph) (S v : Shore G) (hv : G.proper v)
    (hl : G.proper (S \ v)) (hr : G.proper (S ∪ v)) (y : Point G)
    (hy : ∀ U, G.proper U → 2 ≤ G.mass y (G.cut univ U)) :
    1 ≤ G.mass y (G.away (G.cut univ S) v) + 2 * G.halfSlack y v := by sorry

/-- lem:leaves. The removed labels are temporary edges of the working forest. -/
theorem leaves_and_splitting (G : Graph) (a : Climb G) (ha : a.valid) (i : ℕ) (hi : i < a.p.count)
    (A : Edges G) (hA : a.prefixOK i A) (j : ℕ) (hj : j ≤ periodB)
    (flags : Finset (Shore G)) (hinv : a.invariant i A j flags) :
    let b := penaltyBound periodB True
    (∀ v ∈ a.parts i,
      let l := (a.leaves i A v).card
      3 ≤ l → ((l : ℝ)-2)/2 ≤ (1-b)*l-2 ∧ (1-b)*l-2 ≤ 2 * a.account i v) ∧
    ∀ C ∈ a.parts (i+1), 2 ≤ (a.kids i C).card →
      (∃ R ⊆ G.internal (G.exposedBridges a.x A (a.reserve i A)) C,
        (R.card : ℝ) ≤ 4 * a.U i C ∧ ∀ v ∈ a.kids i C,
          (G.internal R v).card ≤ (a.leaves i A v).card - 2 ∧ a.onPaths i A v R) ∧
      ∀ v ∈ a.kids i C, a.eligibleChild i v → a.onPaths i A v ∅ ∧
        ∀ B ∈ a.leaves i A v, 4/5 < 1-b-1/20 ∧
          1-b-1/20 ≤ G.mass a.x (G.cut (a.external i C) B) := by sorry

/-- lem:sparse. Cuts with no path crossing test the contracted quotient. -/
theorem sparse_path_purchase : ∃ M : Machine, ∀ (G : Graph) (P X : Edges G),
    G.paths P → (∀ e ∈ X, ¬ G.joined P (G.ends e).1 (G.ends e).2) →
    (∀ u v, G.joined (P ∪ X) u v) →
    ∃ Y ⊆ X, M.runs (graphWord G ++ setWord P ++ setWord X) (setWord Y) ∧
      Y.card ≤ 2 * ((G.components P).card - 1) ∧
      ∀ e ∈ X \ Y, let (u,v) := G.ends e
        (∀ S, G.separates S u v → G.cut P S = ∅ → 2 ≤ (G.cut Y S).card) ∧
        (G.degree P u ≤ 1 → G.degree P v ≤ 1 → G.robust (P ∪ Y) u v) := by sorry

/-- lem:smallcert. This includes a component that does not merge. -/
theorem small_certificates (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ)
    (h : a.ready t i) (hs : a.bandStep t i) (C : Shore G) (hc : C ∈ a.parts (i+1))
    (hr : (a.kids i C).card ≤ largeL) :
    a.invariantAt (i+1) (t.bought (i+1)) C (Climb.age t i + 1) (C ∈ t.flags (i+1))
      (a.postPenalty t i) := by sorry

/-- lem:largepurchase. The finite prefix provides the histories of terminal
cuts. A successful purchase records the connectors used to classify deferrals. -/
theorem large_purchase : ∃ M : Machine, ∀ (G : Graph) (g d : Guide G) (p : Grid)
    (t : Trace G) (i : ℕ) (C : Shore G),
    let a : Climb G := ⟨d,p,realPoint g⟩
    let A := t.entry i
    let save := C ∈ t.saving i
    let input := graphWord G ++ guideWord g ++ guideWord d ++ p.word ++ natWord i ++
      setWord C ++ a.traceWord t i
    a.ready t i → a.large i C →
      (∃ T w, a.terminalAt t i C T ∧ G.violates T a.x w ∧ M.runs input (false :: w)) ∨
      ∃ Y K, M.runs input (true :: (setWord Y ++ setWord K)) ∧ a.largeRule i A C save Y K ∧
        let r : ℝ := (a.kids i C).card
        let b := penaltyBound periodB (¬ save)
        (Y.card : ℝ) ≤ (if save then 2-(beta : ℝ) else 2) * (r-1) +
          10^6 * (b*r + a.F i C) + if save then (2*b*r + 2*a.U i C)/tinyT else 0 := by sorry

/-- lem:largecert. A fresh crossing uses a new basic, shifted or bank
certificate, independent of the earlier penalties. -/
theorem large_certificates (G : Graph) (a : Climb G) (t : Trace G) (i : ℕ)
    (h : a.ready t i) (hs : a.bandStep t i) (C : Shore G) (hc : a.large i C) :
    let B := t.bought (i+1)
    let R := a.reserve (i+1) B
    a.invariantAt (i+1) B C (Climb.age t i + 1) (C ∈ t.flags (i+1)) (a.postPenalty t i) ∧
    ∀ S, G.exposed a.x B R S → (a.fresh t i C S).Nonempty →
      ∃ P, a.freshPenalty t i C S P ∧
        a.cert (i+1) B S (4*(rho : ℝ) + if C ∈ t.saving i then (tinyT : ℝ) else 0) P := by sorry

/-- lem:reset -/
theorem reset_certificates (G : Graph) (a : Climb G) (ha : a.valid)
    (t : Trace G) (i : ℕ) (hi : i < a.p.count) (h : a.history t i)
    (hr : Climb.resetAt t i) (hp : a.resetRule t i) :
    a.invariant i (t.entry i) 0 (t.flags i) (a.entryPenalty t i) := by sorry

/-- lem:encoding. Every ready prefix has polynomial length. A large merger
admits a terminal index, with all tests fixed independently of the comparison
point. Multipliers are on the original physical coordinates. -/
theorem terminal_encoding : ∃ bound : Polynomial ℕ, ∀ (G : Graph) (a : Climb G)
    (t : Trace G) (i : ℕ), a.ready t i →
    (a.traceWord t i).length ≤ bound.eval (graphWord G).length ∧
    ∀ C, a.large i C → (∃ T, a.terminalAt t i C T) ∧
      ∀ T, a.terminalAt t i C T →
        G.terminalOK T ∧ G.certified T ∧
        (a.traceWord t i ++ G.terminalWord T).length ≤ bound.eval (graphWord G).length ∧
        ∀ U J, G.rowIndex T U J → G.quarter T U J ∧
          (G.terminalWord T ++ familyWord U ++ setWord J).length ≤
            bound.eval (graphWord G).length := by sorry

/-- lem:resetcost. Select the residue before seeing any of the purchases.
The same bound applies if a violated row stops the algorithm early. -/
theorem reset_cost : ∃ M : Machine, ∀ (G : Graph) (g d : Guide G) (p : Grid),
    let a : Climb G := ⟨d,p,realPoint g⟩
    a.valid → ∃ r < periodB,
      M.runs (graphWord G ++ guideWord g ++ guideWord d ++ p.word) (natWord r) ∧
      a.resetBound r ≤ G.dot d a.x / 10^58 ∧
      ∀ (t : Trace G) (n : ℕ), n ≤ p.count → t.residue = r → a.history t n →
        a.resetCost t n ≤ a.resetBound r := by sorry

/-! ## Local purchases at large mergers -/

/-- lem:odd-loss. Only the rational vector is input. The same optimal
distribution meets the bound for every admissible vector of errors. -/
theorem odd_set_loss : ∃ M : Machine, ∀ (G : Graph) (y : Guide G),
    let x := realPoint y
    (∀ e, (G.ends e).1 ≠ (G.ends e).2) → (∀ e, 0 ≤ x e) →
    (∀ v, G.mass x (G.cut univ {v}) ≤ 1) →
    ∃ w : Mix (Edges G), M.runs (graphWord G ++ guideWord y) (mixWord setWord w) ∧
      distribution w ∧ (∀ a ∈ w, ∀ v, G.degree a.1 v ≤ 1) ∧
      (∀ e, mean w (fun H => G.incidence H e) ≤ x e) ∧
      ∀ err : V G → ℝ, (∀ v, 0 ≤ err v) →
        (∀ S : Shore G, Odd S.card → 2 * G.mass x (G.internal univ S) ≤
          (S.card : ℝ) - 1 + ∑ v ∈ S, err v) →
        G.mass x univ - (∑ v, err v) / 2 ≤ mean w (fun H => H.card) := by sorry

/-- lem:M-valid. Sum the individual demands on U and use parity. -/
theorem terminal_rows (G : Graph) (T : Terminal G) (ht : G.terminalOK T)
    (hd : ∀ O, G.integral O → ∀ v ∈ T.blocks, G.demandHolds T v (G.incidence O))
    (U : Finset (Shore G)) (J : Edges G) (hi : G.rowIndex T U J) (H : Edges G)
    (hf : G.integral H) :
    let y := G.incidence H
    ((∑ v ∈ U, (T.demand v : ℝ)) - J.card + 1)/2 ≤
      G.mass y (G.internal T.labels (U.biUnion id)) +
        G.mass y (G.cut T.labels (U.biUnion id) \ J) + ∑ v ∈ U, G.evalPenalty (T.penalty v) y := by sorry

/-- lem:terminal. Each support element is a set of distinct physical labels.
The error terms are the total penalty R and the positive overload P. -/
theorem terminal_matching : ∃ M : Machine, ∀ (G : Graph) (g : Guide G) (T : Terminal G),
    let x := realPoint g
    let input := graphWord G ++ guideWord g ++ G.terminalWord T
    let P := ∑ v ∈ T.blocks, max 0 (G.mass x (G.cut T.labels v) - T.demand v)
    let R := ∑ v ∈ T.blocks, G.evalPenalty (T.penalty v) x
    G.ordinary x → G.terminalOK T →
    (∀ O, G.integral O → ∀ v ∈ T.blocks, G.demandHolds T v (G.incidence O)) →
      (∃ w, M.runs input (false :: w) ∧ G.violates T x w) ∨
      ∃ w : Mix (Edges G), M.runs input (true :: mixWord setWord w) ∧ distribution w ∧
        (∀ a ∈ w, a.1 ⊆ T.labels ∧ ∀ v ∈ T.blocks, (G.cut a.1 v).card ≤ T.demand v) ∧
        (∀ e, mean w (fun H => G.incidence H e) ≤ x e) ∧
        G.mass x T.labels - R - 5*P/2 ≤ mean w (fun H => H.card) := by sorry

/-- lem:mixed. I designates the additional isolated vertices. Every other
component counts as one open path, even if it is trivial. -/
theorem mixed_certificate : ∃ M : Machine, ∀ (G : Graph) (F X : Edges G)
    (I : Finset (Shore G)), G.paths F → G.betweenChildren F X →
    I ⊆ G.components F → (∀ D ∈ I, D.card = 1) →
    ∃ H ⊆ X, M.runs (graphWord G ++ setWord F ++ setWord X ++ familyWord I) (setWord H) ∧
      H.card ≤ 2 * I.card + 4 * (G.components F \ I).card ∧
      ∀ e ∈ X \ H, G.protectedLabel (F ∪ H) e := by sorry

/-- lem:long. The path consists of free old paths F and paid connectors J.
Each long interval spans at least two connectors. -/
theorem long_labels : ∃ ordinary saving : Machine, ∀ (G : Graph) (F J X : Edges G),
    let n := (G.components F).card
    let input := graphWord G ++ setWord F ++ setWord J ++ setWord X
    1 ≤ n → Disjoint F J → G.tree (F ∪ J) → G.paths (F ∪ J) →
    (∀ e ∈ X, 2 ≤ (G.route (F ∪ J) e ∩ J).card) →
    (∃ H ⊆ J ∪ X, ordinary.runs input (setWord H) ∧ J ⊆ H ∧ H.card ≤ 2 * (n - 1) ∧
      ∀ e ∈ X, G.protectedLabel (F ∪ H) e) ∧
    ((∀ e ∈ X, G.localTerminals F e) →
      ∃ H ⊆ J ∪ X, saving.runs input (setWord H) ∧ (∀ v w, G.joined (F ∪ H) v w) ∧
        (H.card : ℝ) ≤ (n : ℝ) - 1 + 9 * n / 10 + 8 ∧
        ∀ e ∈ X ∪ (J \ H), G.protectedLabel (F ∪ H) e) := by sorry

/-- lem:paths-cycles. J is the provisional matching after the temporary
splits R. Use the actual nonterminal incidence as Q in (10). -/
theorem paths_and_cycles : ∃ M : Machine, ∀ (G : Graph) (y : Guide G)
    (F X R J : Edges G) (U : Finset (Shore G)), G.provisional F X R J U →
    (∀ e ∈ X, 0 ≤ y e) →
    let k := (G.components F).card
    let p := (G.openPieces (F \ R) J).card
    let v₂ := G.twoCycleCount (F \ R) J
    let Q := G.nonterminalMass F X U (realPoint y)
    ∃ H A, M.runs (graphWord G ++ guideWord y ++ setWord F ++ setWord X ++
        setWord R ++ setWord J ++ familyWord U) (setWord H ++ setWord A) ∧
      G.chainPurchase F X R J H ∧ G.chainPurchase F X R J A ∧
      (∀ e ∈ G.localDeferrals F X H, G.consecutive F J e) ∧
      (∀ S, (G.cut (F ∪ A) S).card = 1 →
        let D := G.openCrossings F X J A S
        D.Nonempty → (G.cut ((F \ R) ∪ J) S).card = 1 ∧ G.mass (realPoint y) D < tinyT) ∧
      H.card ≤ 2*k + 14*p ∧
      (A.card : ℝ) ≤ 2*k - ((k : ℝ) - v₂)/10 + 15*p + Q/tinyT := by sorry

/-! ## Complementary banks -/

/-- lem:pairtriple. Y includes the nonterminal labels in complementary banks. -/
theorem pair_triple_bounds (G : Graph) (F X R : Edges G) (C : Shore G)
    (U : Finset (Shore G)) (x : Point G) (h : G.bankInstance F X R C U x) :
    let Y := G.complementaryLabels F X U
    (∀ D ∈ G.bankChildren F C, 0 ≤ G.bankDeficit Y x D) ∧
    ∀ B ⊆ G.bankChildren F C, B.card = 2 ∨ B.card = 3 →
      G.mass x (G.internal Y (B.biUnion id)) ≤
        (B.card : ℝ) - 1 + ∑ D ∈ B, G.childSlack x D := by sorry

/-- lem:bank. J records the open chains. A deferred label must share a bank
with its unique purchased connector, and both incident slacks are small. -/
theorem complementary_banks : ∃ M : Machine, ∀ (r : ℚ) (G : Graph) (y : Guide G)
    (F X R : Edges G) (C : Shore G) (U : Finset (Shore G)), 0 < r → r < 1/4 →
    let x := realPoint y
    G.bankInstance F X R C U x →
    let B := G.bankChildren F C
    let Y := G.complementaryLabels F X U
    let d := ∑ D ∈ B, G.childSlack x D
    let err := 1 + (∑ D ∈ B, (G.bankDeficit Y x D + G.childSlack x D)) + R.card
    ∃ H ⊆ X, ∃ J, M.runs (ratWord r ++ graphWord G ++ guideWord y ++ setWord F ++
        setWord X ++ setWord R ++ setWord C ++ familyWord U) (setWord H ++ setWord J) ∧
      (H.card : ℝ) ≤ (2 - 25/10^8) * B.card + 1500*err + 2*d/r ∧
      (∀ v ∈ C, ∀ w ∈ C, G.joined (F ∪ H) v w) ∧ G.bankChains F X H J U ∧
      ∀ e ∈ G.localDeferrals F X H, ∃ j ∈ J,
        H.filter (G.sameLocalBank F e) = {j} ∧
        ∀ D ∈ B, e ∈ G.cut X D → D ∈ U ∧ G.childSlack x D ≤ r := by sorry

/-! ## Cycle assembly and rounding -/

/-- prop:frontier. One machine per fixed ratio and arity produces a single
solution before the comparison vector is chosen. -/
theorem cycle_assembly (q : ℝ) (hq : 1 < q) (hq' : q ≤ 2) (L : ℕ) (hl : 2 ≤ L) :
    ∃ M : Machine, ∀ (G : Graph) (d : Guide G),
      G.normal → G.feasible univ → 1 < G.k → G.spaced d q →
      ∃ H, M.runs (graphWord G ++ guideWord d) (setWord H) ∧ G.feasible H ∧
        ∀ O, G.integral O →
          let y := G.incidence O
          let lambda := 10^7 * (L : ℝ) / (q - 1)
          (G.cost d H : ℝ) ≤ G.dot d y + 10^4 * G.heavyWeight d L +
            2*lambda*(G.dot d y - G.mst d) := by sorry

/-- lem:frontierlocal. Neither the frontier nor its joining labels are
inputs. Unavailability is allowed only if there is no comparison pair. -/
theorem join_frontier : ∃ M : Machine, ∀ (G : Graph) (d g : Guide G) (C : Shore G)
    (X : Edges G) (table : List (State G)),
    let u := realPoint g
    let input := graphWord G ++ guideWord d ++ guideWord g ++ setWord C ++ setWord X ++
      listWord G.stateWord table
    G.normal → G.feasible univ → 1 < G.k → G.spaced d 1 → G.boxed u →
    G.stateIndex d u C X → G.stateTable d u C table →
      (M.runs input [false] ∧ ¬ ∃ 𝓕 B, G.frontier d C X table 𝓕 ∧ G.joinsFrontier C X 𝓕 B) ∨
      ∃ H, M.runs input (true :: setWord H) ∧ G.statePurchase C X H ∧
        ∀ 𝓕 B, G.frontier d C X table 𝓕 → G.joinsFrontier C X 𝓕 B →
          let Q := G.interCluster C 𝓕
          (G.cost d H : ℝ) ≤ (∑ F ∈ 𝓕, G.stopPrice d C X table F) +
            2500 * (∑ e ∈ Q, (d e : ℝ) * u e) + 2500 * G.cost d B := by sorry

/-- lem:oracle. Both outcomes refer to the original prices and guide. -/
theorem rounding_oracle (assembly : Machine) (ha : assembles assembly qGrid largeL) :
    ∃ M : Machine, ∀ (G : Graph) (g : Guide G),
      let x := realPoint g
      let input := graphWord G ++ guideWord g
      G.context x →
        (∃ H, M.runs input (false :: setWord H) ∧ G.feasible H ∧
          (G.price H : ℝ) ≤ (2 - (epsilon kappa : ℝ))*G.z x) ∨
        ∃ w, M.runs input (true :: w) ∧ G.separatesDiamond assembly x w := by sorry

end WeightedECSS
