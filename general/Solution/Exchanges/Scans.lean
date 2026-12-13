module

public import Solution.Graph.Connectivity

/-! Connectivity and acyclicity of a scan, for any order respecting its upper endpoints. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private def scanStep (G : Graph) (D : Arcs G) (U : E G → ℝ)
    (R : Edges G) (e : E G) : Edges G :=
  if G.joined (G.proj (G.cheapArcs D (U e)) ∪ R) (G.ends e).1 (G.ends e).2
  then R else insert e R

private theorem scanStep_subset (G : Graph) (D : Arcs G) (U : E G → ℝ)
    (R : Edges G) (e : E G) : R ⊆ scanStep G D U R e := by
  unfold scanStep
  split
  · exact Subset.rfl
  · exact subset_insert _ _

private theorem scanStep_sub (G : Graph) (D : Arcs G) (U : E G → ℝ)
    (R : Edges G) (e : E G) : scanStep G D U R e ⊆ insert e R := by
  unfold scanStep
  split
  · exact subset_insert _ _
  · exact Subset.rfl

private theorem fold_subset (G : Graph) (D : Arcs G) (U : E G → ℝ)
    (R : Edges G) (l : List (E G)) : R ⊆ l.foldl (scanStep G D U) R := by
  induction l generalizing R with
  | nil => exact Subset.rfl
  | cons e l ih => exact (scanStep_subset G D U R e).trans (ih _)

private theorem cheap_proj_mono (G : Graph) (D : Arcs G) {s t : ℝ} (h : s ≤ t) :
    G.proj (G.cheapArcs D s) ⊆ G.proj (G.cheapArcs D t) := by
  apply image_subset_image
  intro a ha
  obtain ⟨haD, haCost⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨haD, haCost.trans h⟩

private theorem scan_covers (G : Graph) (D : Arcs G) (U : E G → ℝ)
    (l : List (E G)) (R : Edges G)
    (horder : l.Pairwise fun e f => U e ≤ U f)
    (hcost : ∀ e ∈ l, (G.c e : ℝ) ≤ U e)
    (hR : ∀ e ∈ R, ∀ f ∈ l, (G.c e : ℝ) ≤ U f) :
    ∀ e ∈ l, G.joined ((G.proj D ∪ l.foldl (scanStep G D U) R).filter
      fun f => (G.c f : ℝ) ≤ U e) (G.ends e).1 (G.ends e).2 := by
  induction l generalizing R with
  | nil => simp
  | cons f l ih =>
    intro e he
    have hsort := List.pairwise_cons.mp horder
    rcases List.mem_cons.mp he with rfl | he
    · have hcarry := fold_subset G D U (scanStep G D U R e) l
      have hR' : R ⊆ l.foldl (scanStep G D U) (scanStep G D U R e) :=
        (scanStep_subset G D U R e).trans hcarry
      by_cases hj : G.joined (G.proj (G.cheapArcs D (U e)) ∪ R) (G.ends e).1 (G.ends e).2
      · apply joined_mono _ _ hj
        intro a ha
        rcases mem_union.mp ha with ha | ha
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
          obtain ⟨hbD, hbCost⟩ := mem_filter.mp hb
          exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hbD), hbCost⟩
        · exact mem_filter.mpr ⟨mem_union_right _ (hR' ha), hR _ ha _ (List.mem_cons_self ..)⟩
      · apply joined_of_mem
        apply mem_filter.mpr
        exact ⟨mem_union_right _ (hcarry (by simp [scanStep, hj])),
          hcost _ (List.mem_cons_self ..)⟩
    · apply ih (scanStep G D U R f) hsort.2 (fun a ha => hcost a (List.mem_cons_of_mem _ ha)) _ e he
      intro a ha b hb
      rcases mem_insert.mp (scanStep_sub G D U R f ha) with rfl | ha
      · exact (hcost _ (List.mem_cons_self ..)).trans (hsort.1 _ hb)
      · exact hR _ ha _ (List.mem_cons_of_mem _ hb)

private theorem scan_preserves_forest (G : Graph) (D : Arcs G) (U : E G → ℝ) (t : ℝ)
    (l : List (E G)) (R : Edges G)
    (hR : ∀ e ∈ G.active U R t,
      ¬ G.joined (G.proj (G.cheapArcs D t) ∪ (G.active U R t).erase e)
        (G.ends e).1 (G.ends e).2) :
    ∀ e ∈ G.active U (l.foldl (scanStep G D U) R) t,
      ¬ G.joined (G.proj (G.cheapArcs D t) ∪
        (G.active U (l.foldl (scanStep G D U) R) t).erase e) (G.ends e).1 (G.ends e).2 := by
  induction l generalizing R with
  | nil => exact hR
  | cons f l ih =>
    apply ih
    intro e he hj
    by_cases htest : G.joined (G.proj (G.cheapArcs D (U f)) ∪ R)
        (G.ends f).1 (G.ends f).2
    · exact hR e (by simpa [scanStep, htest] using he) (by simpa [scanStep, htest] using hj)
    · have hactive : G.active U (scanStep G D U R f) t =
          if (G.c f : ℝ) ≤ t ∧ t ≤ U f then insert f (G.active U R t)
          else G.active U R t := by
        classical
        rw [scanStep, ite_eq_right htest, active, filter_insert]
        rfl
      rw [hactive] at he hj
      by_cases hft : (G.c f : ℝ) ≤ t ∧ t ≤ U f
      · rw [ite_eq_left hft] at he hj
        have hf : ¬ G.joined (G.proj (G.cheapArcs D t) ∪ G.active U R t)
            (G.ends f).1 (G.ends f).2 :=
          fun h => htest (joined_mono _ (union_subset_union
            (cheap_proj_mono G D hft.2) (filter_subset _ _)) h)
        have hfn : f ∉ G.active U R t := by
          intro h
          exact hf (joined_of_mem _ (mem_union_right _ h))
        rcases mem_insert.mp he with rfl | he
        · rw [erase_insert hfn] at hj
          exact hf hj
        · have hne : e ≠ f := fun h => hfn (h ▸ he)
          rw [erase_insert_of_ne (Ne.symm hne), union_insert] at hj
          have hmono {v w : V G} := joined_mono G
            (union_subset_union_right (erase_subset e (G.active U R t)))
            (A := G.proj (G.cheapArcs D t) ∪ (G.active U R t).erase e)
            (B := G.proj (G.cheapArcs D t) ∪ G.active U R t) (u := v) (v := w)
          rcases (joined_insert_iff G _ _ _ _).mp hj with hj | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · exact hR e he hj
          · exact hf (joined_trans G (joined_symm G (hmono h₁))
              (joined_trans G (joined_of_mem G (mem_union_right _ he)) (joined_symm G (hmono h₂))))
          · exact hf (joined_trans G (hmono h₂)
              (joined_trans G (joined_symm G (joined_of_mem G (mem_union_right _ he))) (hmono h₁)))
      · rw [ite_eq_right hft] at he hj
        exact hR e he hj

/-- All scanned labels are connected at their upper endpoints, and each set of
active retained labels is a forest after contracting the cheap packing edges. -/
theorem scan_invariants (G : Graph) (D : Arcs G) (A : Edges G) (U : E G → ℝ)
    (R : Edges G) (hs : G.scan D A U R) :
    (∀ e ∈ A, G.joined ((G.proj D ∪ R).filter fun f => (G.c f : ℝ) ≤ U e)
      (G.ends e).1 (G.ends e).2) ∧
    ∀ t : ℝ, ∀ e ∈ G.active U R t,
      ¬ G.joined (G.proj (G.cheapArcs D t) ∪ (G.active U R t).erase e)
        (G.ends e).1 (G.ends e).2 := by
  classical
  obtain ⟨hc, l, _, hl, hsort, rfl⟩ := hs
  have hcost : ∀ e ∈ l, (G.c e : ℝ) ≤ U e := fun e he =>
    (hc e (hl ▸ List.mem_toFinset.mpr he)).2
  constructor
  · intro e he
    exact scan_covers G D U l ∅ hsort hcost (by simp) e (List.mem_toFinset.mp (hl.symm ▸ he))
  · intro t
    exact scan_preserves_forest G D U t l ∅ (by simp [active])

theorem Graph.exists_scan (G : Graph) (D : Arcs G) (A : Edges G) (U : E G → ℝ)
    (hc : ∀ e ∈ A, 0 < G.c e ∧ (G.c e : ℝ) ≤ U e) : ∃ R, G.scan D A U R := by
  let l := (A.sort (· ≤ ·)).mergeSort (fun e f => decide (U e ≤ U f))
  have hl : l.toFinset = A := by
    ext e
    simp [l,List.mem_mergeSort]
  have hn : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (A.sort_nodup _)
  have hsort : l.Pairwise (fun e f => U e ≤ U f) := by
    have h := List.pairwise_mergeSort (le := fun e f : E G => decide (U e ≤ U f))
      (fun a b c hab hbc => by simpa using
        (of_decide_eq_true hab).trans (of_decide_eq_true hbc))
      (fun a b => by simpa using le_total (U a) (U b)) (A.sort (· ≤ ·))
    simpa only [l,decide_eq_true_eq] using h
  exact ⟨l.foldl (scanStep G D U) ∅,hc,l,hn,hl,hsort,rfl⟩

theorem Graph.scan_subset (G : Graph) {D : Arcs G} {A R : Edges G} {U : E G → ℝ}
    (h : G.scan D A U R) : R ⊆ A := by
  obtain ⟨_,l,_,hl,_,rfl⟩ := h
  have hg (l : List (E G)) (B : Edges G) :
      l.foldl (scanStep G D U) B ⊆ B ∪ l.toFinset := by
    induction l generalizing B with
    | nil => simp
    | cons e l ih =>
      have h := ih (scanStep G D U B e)
      exact h.trans ((union_subset_union (scanStep_sub G D U B e) Subset.rfl).trans
        (by simp [union_insert,insert_union]))
  change l.foldl (scanStep G D U) ∅ ⊆ A
  simpa [hl] using hg l ∅

end WeightedECSS
