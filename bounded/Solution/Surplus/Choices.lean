module

public import Model
import Solution.Graph.Connectivity
import Solution.Graph.RootedPaths

/-! Existence of a backup for each tree edge and of a cheapest parity join. -/

public section
noncomputable section
open Finset
set_option autoImplicit false

namespace BoundedWeights.Graph

variable (G : Graph)

lemma exists_backup_at (hn : 2 ≤ G.n) {A T : Edges G} (hA : G.feasible A) (hTree : G.tree T)
    (f : T) : ∃ a ∈ A \ T, f.val ∈ G.route T a := by
  classical
  let r : V G := ⟨0,by omega⟩
  let S := G.rootedShore T r f.val
  have hr : r ∉ S := root_notMem_rootedShore G T r f.val
  have hS : G.proper S :=
    ⟨rootedShore_nonempty G hTree r f.property,fun he => hr (he.symm ▸ mem_univ r)⟩
  have hs := hA S hS
  have hsingle : G.cut T S = {f.val} := cut_rootedShore G hTree r f.property
  have hne : ¬ G.cut A S ⊆ ({f.val} : Edges G) := by
    intro hh
    have h := card_le_card hh
    simp only [card_singleton] at h
    omega
  obtain ⟨e,he,hef⟩ := not_subset.mp hne
  have he' := (mem_cut_iff G A S e).mp he
  have heT : e ∉ T := fun h => hef (hsingle ▸ (mem_cut_iff G T S e).mpr ⟨h,he'.2⟩)
  refine ⟨e,mem_sdiff.mpr ⟨he'.1,heT⟩,?_⟩
  exact (mem_path_iff_crosses G hTree r _ _ _).mpr ⟨f.property,he'.2⟩

lemma exists_cheapest_join (B T : Edges G) : ∃ J, G.cheapestJoin B T J := by
  classical
  let C := (univ : Finset (Edges G)).filter fun J => G.odd J = G.odd T
  have hmem (J : Edges G) : J ∈ C ↔ G.odd J = G.odd T := by simp [C]
  obtain ⟨J,hJ,hmin⟩ := exists_min_image C (G.temporary B) ⟨T,(hmem T).mpr rfl⟩
  exact ⟨J,(hmem J).mp hJ, fun J' hJ' => hmin J' ((hmem J').mpr hJ')⟩

end BoundedWeights.Graph
