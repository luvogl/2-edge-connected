module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.RobustConnectivity
import Solution.Paths.LinkBridges
import Solution.Paths.PathBridges

/-! The retained links preserve robust connectivity. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights

open Graph
variable (G : Graph)

lemma retained_robust_iff {P X Y : Edges G} (hp : G.paths P) (hx : X ⊆ G.exterior P)
    (hy : G.retained P X Y) (u v : V G) : G.robust (P ∪ Y) u v ↔ G.robust (P ∪ X) u v := by
  classical
  have hsub : P ∪ Y ⊆ P ∪ X := union_subset_union Subset.rfl hy.1
  refine ⟨robust_mono G hsub,?_⟩
  intro h S hS
  obtain ⟨hbig,hErase⟩ := (robust_iff_erase G _ _ _).mp h
  have hj := (retained_joined_iff G hx hy u v).mpr hbig
  have hpos := card_pos.mpr (hj S hS)
  by_contra hn
  obtain ⟨e,he⟩ := card_eq_one.mp (show (G.cut (P ∪ Y) S).card = 1 by omega)
  have hbSmall := bridge_of_single_cut G he
  have hbBig : G.bridge (P ∪ X) e := by
    rcases mem_union.mp hbSmall.1 with hP | hY
    · exact (path_bridges G P X Y hp hx hy e hP).mp hbSmall
    · exact ((link_bridges G P X Y hp hx hy).1 e hY).mp hbSmall
  have hsmall := joined_erase_of_common_bridge G hsub hbSmall.1 hbBig hj (hErase e hbBig.1)
  have hempty : G.cut ((P ∪ Y).erase e) S = ∅ := by rw [cut_erase,he]; simp
  exact hS.2 (((joined_iff G _ _ _).mp hsmall S hempty).mp hS.1)

/-- Once the cardinality bound has been proved, the retention certificate supplies sparsity. -/
theorem sparse_of_retained {P X Y : Edges G} (hp : G.paths P) (hx : X ⊆ G.exterior P)
    (hy : G.retained P X Y) (hcard : Y.card ≤ 4*(G.components P).card) : G.sparse P X Y := by
  refine ⟨hy.1,hcard,?_⟩
  intro e he
  obtain ⟨heX,heY⟩ := mem_sdiff.mp he
  apply (retained_robust_iff G hp hx hy _ _).mpr
  apply (robust_ends_iff_not_bridge G (mem_union_right P heX)).mpr
  exact fun hb => heY ((link_bridges G P X Y hp hx hy).2 e heX hb)

end BoundedWeights
