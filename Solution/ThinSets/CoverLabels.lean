module

public import Solution.ThinSets.RatioThreshold
public import Solution.Graph.ForestPaths
import Solution.Graph.Connectivity

/-! Express a thin cover through bounded vertex bags and one bit per tree edge. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma onPath_of_incident {T P : Edges G} (hP : G.shadow T P) {v : V G} {e : E G}
    (he : e ∈ P) (hv : G.incident v e) : G.onPath T P v := by
  obtain ⟨u,w,huw⟩ := hP.2.1
  exact ⟨hP.1,u,w,huw,Or.inr (Or.inr ⟨e,he,hv⟩)⟩

lemma joined_onPath {T P : Edges G} (hT : G.tree T) (hP : G.shadow T P) {u v : V G}
    (hu : G.onPath T P u) (hv : G.onPath T P v) : G.joined P u v := by
  obtain ⟨a,b,rfl⟩ := hP.2.1
  exact joined_trans G (joined_symm G (onPath_joined G hT.1 (hT.2 a b) hu))
    (onPath_joined G hT.1 (hT.2 a b) hv)

structure CoverLabels (G : Graph) where
  bag : V G → Finset (Edges G)
  mark : E G → Bool

@[expose] def CoverLabels.shadows {G : Graph} (A : CoverLabels G) : Finset (Edges G) :=
  univ.biUnion A.bag

@[expose] def CoverLabels.backups {G : Graph} (A : CoverLabels G) (U : Finset (Edges G)) : Finset (Edges G) := by
  classical
  exact U.filter fun P => ∃ e ∈ P, A.mark e = true

structure CoverLabels.valid {G : Graph} (A : CoverLabels G) (T : Edges G) (b : ℕ) (U : Finset (Edges G)) : Prop where
  atVertex : ∀ v, (A.bag v).card ≤ b ∧ ∀ P ∈ A.bag v, G.shadow T P ∧ G.onPath T P v
  shadowAgreement : ∀ e ∈ T, ∀ P, e ∈ P →
    (P ∈ A.bag (G.ends e).1 ↔ P ∈ A.bag (G.ends e).2)
  backupAgreement : ∀ P ∈ U, ∀ e ∈ P, ∀ f ∈ P, ∀ v, G.incident v e → G.incident v f →
    A.mark e = A.mark f
  covered : ∀ e ∈ T, A.mark e = true → ∃ P ∈ A.bag (G.ends e).1, e ∈ P

lemma CoverLabels.mem_bag_iff {G : Graph} {A : CoverLabels G} {T : Edges G} {b : ℕ} {U : Finset (Edges G)}
    (hA : A.valid T b U) (hT : G.tree T) (P : Edges G) (v : V G) :
    P ∈ A.bag v ↔ P ∈ A.shadows ∧ G.onPath T P v := by
  classical
  constructor
  · intro h
    exact ⟨mem_biUnion.mpr ⟨v,mem_univ _,h⟩,(hA.atVertex v).2 P h |>.2⟩
  · rintro ⟨h,hv⟩
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
    obtain ⟨hP,hu'⟩ := (hA.atVertex u).2 P hu
    let S : Shore G := univ.filter (fun j => P ∈ A.bag j)
    have hSub : P ⊆ T := by
      obtain ⟨a,b,rfl⟩ := hP.2.1
      exact filter_subset _ _
    have hCut : G.cut P S = ∅ := (cut_eq_empty_iff G P S).mpr (fun e he => by
      simpa only [S,mem_filter,mem_univ,true_and] using hA.shadowAgreement e (hSub he) P he)
    have hJoin := G.joined_onPath hT hP hu' hv
    have hMem := ((joined_iff G P u v).mp hJoin S hCut).mp (mem_filter.mpr ⟨mem_univ _,hu⟩)
    exact (mem_filter.mp hMem).2

lemma CoverLabels.backup_mark {G : Graph} {A : CoverLabels G} {T P : Edges G} {b : ℕ} {U : Finset (Edges G)}
    (hA : A.valid T b U) (hT : G.tree T) (hP : G.shadow T P) (hU : P ∈ U)
    {e f : E G} (he : e ∈ P) (hf : f ∈ P) (hm : A.mark e = true) : A.mark f = true := by
  classical
  let S : Shore G := univ.filter fun v => ∃ j ∈ P, A.mark j = true ∧ G.incident v j
  have hMark (j : E G) (hj : j ∈ P) (v : V G) (hv : G.incident v j) :
      v ∈ S ↔ A.mark j = true := by
    simp only [S,mem_filter,mem_univ,true_and]
    refine ⟨?_,fun h => ⟨j,hj,h,hv⟩⟩
    rintro ⟨k,hk,hm',hc⟩
    exact (hA.backupAgreement P hU k hk j hj v hc hv).symm.trans hm'
  have hCut : G.cut P S = ∅ := (cut_eq_empty_iff G P S).mpr (fun j hj =>
    (hMark j hj _ (Or.inl rfl)).trans (hMark j hj _ (Or.inr rfl)).symm)
  have hE := G.onPath_of_incident hP he (Or.inl (rfl : (G.ends e).1 = (G.ends e).1))
  have hF := G.onPath_of_incident hP hf (Or.inl (rfl : (G.ends f).1 = (G.ends f).1))
  have hJoin := G.joined_onPath hT hP hE hF
  exact (hMark f hf _ (Or.inl rfl)).mp
    (((joined_iff G P _ _).mp hJoin S hCut).mp ((hMark e he _ (Or.inl rfl)).mpr hm))

theorem CoverLabels.priced_cover {G : Graph} {A : CoverLabels G} {T : Edges G} {r : V G} {b : ℕ} {U : Finset (Edges G)}
    (hA : A.valid T b U) (hT : G.tree T) (hU : G.reference T r U) :
    G.pricedCover T b U A.shadows (A.backups U) := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro P hP
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hP
    exact (hA.atVertex v).2 P h |>.1
  · intro v
    have he : (A.shadows.filter fun P => G.onPath T P v) = A.bag v := by
      ext P
      exact mem_filter.trans (CoverLabels.mem_bag_iff hA hT P v).symm
    rw [he]
    exact (hA.atVertex v).1
  · intro P hP
    obtain ⟨hPU,e,he,hm⟩ := mem_filter.mp hP
    have hPS := (hU.2.1 P hPU).1
    refine (drop_spec G).mpr ⟨hPU,?_⟩
    intro f hf
    have hfT : f ∈ T := by
      obtain ⟨a,b,rfl⟩ := hPS.2.1
      exact (mem_filter.mp hf).1
    obtain ⟨Q,hQ,hfQ⟩ := hA.covered f hfT (CoverLabels.backup_mark hA hT hPS hPU he hf hm)
    exact mem_biUnion.mpr ⟨Q,mem_biUnion.mpr ⟨_,mem_univ _,hQ⟩,hfQ⟩

end BoundedWeights.Graph
