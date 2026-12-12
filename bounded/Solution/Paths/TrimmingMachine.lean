module

public import Solution.Paths.Reduction
public import Solution.Machines.DegreeTrimming
import Solution.Graph.Connectivity

/-! The graph-level invariant for the degree-table scan. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

private def degreeCell (d : ℕ) : DegreeCell := (decide (2 ≤ d),decide (1 ≤ d))

private def cells (A : Edges G) : List DegreeCell := List.ofFn fun v : V G => degreeCell (G.degree A v)

private def entry (e : E G) : Word := natWord (G.ends e).1.val ++ natWord (G.ends e).2.val ++ [decide (G.c e = 0)]

private lemma degreeCell_succ (d : ℕ) : degreeCellNext (degreeCell d) = degreeCell (d+1) := by
  rcases d with _ | d
  · rfl
  · simp [degreeCellNext,degreeCell]

private lemma degree_insert_of_fresh (A : Edges G) (e : E G) (v : V G)
    (he : e ∉ A) (hn : (G.ends e).1 ≠ (G.ends e).2) :
    G.degree (insert e A) v = if v = (G.ends e).1 ∨ v = (G.ends e).2 then G.degree A v+1 else G.degree A v := by
  classical
  have hc : (¬ ((G.ends e).1 ∈ ({v} : Shore G) ↔ (G.ends e).2 ∈ ({v} : Shore G))) ↔
      v = (G.ends e).1 ∨ v = (G.ends e).2 := by
    by_cases h₁ : v = (G.ends e).1
    · simp [h₁,hn,Ne.symm hn]
    · by_cases h₂ : v = (G.ends e).2
      · simp [h₂,hn]
      · simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  have hm : e ∉ G.cut A {v} := fun h => he (((mem_cut_iff G A {v} e).mp h).1)
  unfold Graph.degree
  rw [cut_insert]
  by_cases h : v = (G.ends e).1 ∨ v = (G.ends e).2
  · rw [ite_eq_left h,ite_eq_left (hc.mpr h),card_insert_of_notMem hm]
  · rw [ite_eq_right h,ite_eq_right (fun hp => h (hc.mp hp))]

private lemma cells_insert (A : Edges G) (e : E G) (he : e ∉ A) (hn : (G.ends e).1 ≠ (G.ends e).2) :
    ((cells G A).modify (G.ends e).1.val degreeCellNext).modify (G.ends e).2.val degreeCellNext =
      cells G (insert e A) := by
  have hv : (G.ends e).1.val ≠ (G.ends e).2.val := fun h => hn (Fin.ext h)
  apply List.ext_getElem
  · simp [cells]
  · intro i hi hj
    let v : V G := ⟨i,by simpa [cells] using hj⟩
    have hcell : (cells G A)[i]'(by simpa [cells] using hj) = degreeCell (G.degree A v) := by
      simp [cells,v]
    have hins : (cells G (insert e A))[i] = degreeCell (G.degree (insert e A) v) := by
      simp [cells,v]
    rw [hins,degree_insert_of_fresh G A e v he hn,List.getElem_modify,List.getElem_modify]
    by_cases h₁ : (G.ends e).1.val = i
    · have h₂ : (G.ends e).2.val ≠ i := fun h => hv (h₁.trans h.symm)
      have h : v = (G.ends e).1 := Fin.ext h₁.symm
      simp [h₁,h₂,h,hcell,degreeCell_succ]
    · by_cases h₂ : (G.ends e).2.val = i
      · have h : v = (G.ends e).2 := Fin.ext h₂.symm
        simp [h₁,h₂,h,hcell,degreeCell_succ]
      · have hn₁ : v ≠ (G.ends e).1 := fun h => h₁ (congrArg Fin.val h).symm
        have hn₂ : v ≠ (G.ends e).2 := fun h => h₂ (congrArg Fin.val h).symm
        simp [h₁,h₂,hn₁,hn₂,hcell]

private lemma runs_trim_edge (A : Edges G) (e : E G) (mask : Word) (he : e ∉ A)
    (hn : (G.ends e).1 ≠ (G.ends e).2) :
    let B := G.keepPathEdge A e
    Machine.pathTrimStep.runs (frameWord (degreeStateWord (cells G A) mask) (entry G e))
      (degreeStateWord (cells G B) (decide (e ∈ G.free ∧ e ∉ B) :: mask)) := by
  classical
  let u := (G.ends e).1
  let v := (G.ends e).2
  have hu : u.val < (cells G A).length := by simp [cells]
  have hv : v.val < (cells G A).length := by simp [cells]
  have h := Machine.runs_pathTrimStep (cells G A) mask u.val v.val hu hv (decide (G.c e = 0))
  dsimp only at h
  have h₁ : (cells G A)[u.val].1 = decide (2 ≤ G.degree A u) := by simp [cells,degreeCell]
  have h₂ : (cells G A)[v.val].1 = decide (2 ≤ G.degree A v) := by simp [cells,degreeCell]
  rw [h₁,h₂] at h
  have hfree : e ∈ G.free ↔ G.c e = 0 := by simp [Graph.free]
  let accept : Prop := e ∈ G.free ∧ G.degree A u < 2 ∧ G.degree A v < 2
  have hc : (decide (G.c e = 0) && !decide (2 ≤ G.degree A u) && !decide (2 ≤ G.degree A v)) =
      decide accept := by
    rw [← decide_not,← decide_not]
    simp only [accept,hfree,not_le,Bool.decide_and,Bool.and_assoc]
  rw [hc] at h
  change Machine.pathTrimStep.runs _ (degreeStateWord (cells G (G.keepPathEdge A e)) _)
  by_cases ha : accept
  · have hB : G.keepPathEdge A e = insert e A := by unfold Graph.keepPathEdge; exact ite_eq_left ha
    rw [hB]
    simpa [entry,u,v,ha,cells_insert G A e he hn] using h
  · have hB : G.keepPathEdge A e = A := by unfold Graph.keepPathEdge; exact ite_eq_right ha
    rw [hB]
    simpa [entry,u,v,ha,he,hfree] using h

private lemma keep_subset (A : Edges G) (e : E G) :
    A ⊆ G.keepPathEdge A e ∧ G.keepPathEdge A e ⊆ insert e A := by
  classical
  unfold Graph.keepPathEdge
  split
  · exact ⟨subset_insert _ _,Subset.rfl⟩
  · exact ⟨Subset.rfl,subset_insert _ _⟩

private lemma keep_fold_membership (es : List (E G)) (A : Edges G) :
    let B := es.foldl G.keepPathEdge A
    A ⊆ B ∧ ∀ e ∈ B, e ∈ A ∨ e ∈ es := by
  induction es generalizing A with
  | nil => exact ⟨Subset.rfl,fun _ h => Or.inl h⟩
  | cons e es ih =>
    obtain ⟨hAB,hB⟩ := keep_subset G A e
    have h := ih (G.keepPathEdge A e)
    refine ⟨hAB.trans h.1,?_⟩
    intro f hf
    rcases h.2 f hf with hkeep | hrest
    · rcases mem_insert.mp (hB hkeep) with rfl | hmem
      · exact Or.inr (List.mem_cons_self)
      · exact Or.inl hmem
    · exact Or.inr (List.mem_cons_of_mem _ hrest)

private lemma trim_trace (es : List (E G)) (A : Edges G) (mask : Word) (hnd : es.Nodup)
    (hdisj : ∀ e ∈ es, e ∉ A) (hloop : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    let B := es.foldl G.keepPathEdge A
    InputBoundedWordFold Machine.pathTrimStep (degreeStateWord (cells G A) mask)
      (es.map (entry G)) (degreeStateWord (cells G B) ((es.map fun e => decide (e ∈ G.free ∧ e ∉ B)).reverse ++ mask)) := by
  induction es generalizing A mask with
  | nil => exact .nil _
  | cons e es ih =>
    let A' := G.keepPathEdge A e
    let B := es.foldl G.keepPathEdge A'
    have he : e ∉ A := hdisj e List.mem_cons_self
    have hnext := runs_trim_edge G A e mask he (hloop e)
    have hdisj' (a : E G) (ha : a ∈ es) : a ∉ A' := by
      intro h
      rcases mem_insert.mp ((keep_subset G A e).2 h) with rfl | h
      · exact (List.nodup_cons.mp hnd).1 ha
      · exact hdisj a (List.mem_cons_of_mem _ ha) h
    have hrest := ih A' (decide (e ∈ G.free ∧ e ∉ A') :: mask) (List.nodup_cons.mp hnd).2 hdisj'
    have same : e ∈ B ↔ e ∈ A' := by
      have h := keep_fold_membership G es A'
      exact ⟨fun hf => (h.2 e hf).resolve_right (List.nodup_cons.mp hnd).1,fun hf => h.1 hf⟩
    have hwidth : (degreeStateWord (cells G A') (decide (e ∈ G.free ∧ e ∉ A') :: mask)).length ≤
        (degreeStateWord (cells G A) mask).length + (entry G e).length := by
      simp only [degreeStateWord,frameWord_length,degreeCells_length,cells,entry,
        List.length_ofFn,List.length_cons,List.length_append]
      have h : ∀ n, 0 < (natWord n).length := by intro n; simp [natWord]
      have h₁ := h (G.ends e).1.val
      have h₂ := h (G.ends e).2.val
      omega
    change InputBoundedWordFold Machine.pathTrimStep (degreeStateWord (cells G A) mask)
      (entry G e :: es.map (entry G))
      (degreeStateWord (cells G B) (((e :: es).map fun e => decide (e ∈ G.free ∧ e ∉ B)).reverse ++ mask))
    refine .cons hnext hwidth ?_
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,same] using hrest

private lemma runs_trimPaths_graph (suffix : Word) (hn : ∀ e, (G.ends e).1 ≠ (G.ends e).2) :
    Machine.trimPaths.runs (graphWord G ++ suffix) (setWord G.greedyPathTrim) := by
  let es := List.ofFn fun e : E G => e
  let B := es.foldl G.keepPathEdge ∅
  have hnd : es.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have h := trim_trace G es ∅ [] hnd (by simp) hn
  have hinit : cells G ∅ = List.replicate G.n (false,false) := by
    simp [cells,degreeCell,Graph.degree,Graph.cut,List.ofFn_const]
  have hmask : (es.map fun e => decide (e ∈ G.free ∧ e ∉ B)) = setWord G.greedyPathTrim := by
    simp only [es,List.map_ofFn,Function.comp_def,setWord,Graph.greedyPathTrim,B,mem_sdiff]
  change InputBoundedWordFold Machine.pathTrimStep (degreeStateWord (cells G ∅) [])
    (es.map (entry G)) (degreeStateWord (cells G B) ((es.map fun e => decide (e ∈ G.free ∧ e ∉ B)).reverse ++ [])) at h
  rw [hinit,List.append_nil,hmask] at h
  have h' := Machine.runs_trimPaths G suffix (setWord G.greedyPathTrim).reverse (cells G B) (by
    simpa [es,entry,List.map_ofFn,Function.comp_def,B] using h)
  simpa only [List.reverse_reverse] using h'

theorem Machine.runs_pathReduction : ∀ (G : Graph) (K : ℚ) (g : Guide G),
    let x := realPoint g
    G.context K x → G.slack x/G.z x < gamma K → G.delta x < gamma K →
    ∃ R ⊆ G.free, Machine.trimPaths.runs (graphWord G ++ guideWord g) (setWord R) ∧ (R.card : ℝ) ≤ 2*G.slack x ∧
      let N := G.promote R
      let y := G.extend R x
      N.pathContext K y ∧ N.k = G.k + R.card ∧ N.z y = G.z x + R.card ∧
      N.z y ≤ (1+2*gamma K)*G.z x ∧ N.slack y = G.slack x ∧
      ∀ H, N.purchase H → G.purchase (H ∩ G.links) ∧ G.price (H ∩ G.links) ≤ N.price H := by
  intro G K g x hx hd hδ
  have hr := greedy_path_reduction G K x hx hd hδ
  exact ⟨G.greedyPathTrim,hr.1,runs_trimPaths_graph G (guideWord g) hx.2.2.1.2.1,hr.2⟩

/-- The degree scan witnesses the polynomial-time path reduction. -/
theorem path_reduction : ∃ M : Machine, ∀ (G : Graph) (K : ℚ) (g : Guide G),
    let x := realPoint g
    G.context K x → G.slack x/G.z x < gamma K → G.delta x < gamma K →
    ∃ R ⊆ G.free, M.runs (graphWord G ++ guideWord g) (setWord R) ∧ (R.card : ℝ) ≤ 2*G.slack x ∧
      let N := G.promote R
      let y := G.extend R x
      N.pathContext K y ∧ N.k = G.k + R.card ∧ N.z y = G.z x + R.card ∧
      N.z y ≤ (1+2*gamma K)*G.z x ∧ N.slack y = G.slack x ∧
      ∀ H, N.purchase H → G.purchase (H ∩ G.links) ∧ G.price (H ∩ G.links) ≤ N.price H :=
  ⟨Machine.trimPaths,Machine.runs_pathReduction⟩

end BoundedWeights
