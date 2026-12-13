module

public import Solution.Frontier.ConsecutiveStops
public import Solution.Frontier.FrontierRouteBudget
public import Solution.Frontier.CheckedRoute
import Mathlib.Tactic

/-! Any comparison frontier compatible with the guess induces a legal
route. Its total charge is at most the bound in the local lemma. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierRoutes
open Graph

variable (p : FrontierRoutes)

private lemma comparison_ready {F : Finset (Shore p.a.G)} (hF : p.a.G.frontier p.a.d p.a.C p.a.X p.a.table F)
    (B : Edges p.a.G) (hB : p.a.G.joinsFrontier p.a.C p.a.X F B)
    {i : p.Column} (hi : p.ranks.shore i ∈ expandedMembers p.a.G p.a.heavyLabels p.a.C F)
    (hN : p.need i = true) :
    ∃ e ∈ B, p.ready i e = true := by
  let f : ChosenFrontier := ⟨p.a,F,hF,B⟩
  have hTests := p.tested_of_need hN
  cases hAnswer : p.inspected i with
  | none => simp [need,hAnswer] at hN
  | some b =>
    have hNo : ¬ p.usesVirtual i b := by simpa only [need,hAnswer,Option.elim_some,decide_eq_true_eq] using hN
    have findEdge (r : Removal p.a.G p.a.heavyLabels) (he : r.expanded = p.ranks.shore i)
        (hp : r.physical = p.physical i)
        (available : ∀ b' : p.a.RemovalCut r,
          (B ∩ p.a.bypasses r b').Nonempty ∨ p.a.usesVirtual r b') :
        ∃ e ∈ B, p.ready i e = true := by
      let b' : p.a.RemovalCut r := p.transport he.symm b
      have hL : b'.left = b.left := p.transport_left he.symm b
      have hR : b'.right = b.right := p.transport_right he.symm b
      have hVirt : p.a.usesVirtual r b' ↔ p.usesVirtual i b := by
        simp only [usesVirtual,FrontierInput.usesVirtual,FrontierInput.physicalLeft,hp,hL]
      obtain ⟨e,he⟩ := (available b').resolve_right (fun h => hNo (hVirt.mp h))
      exact ⟨e,(mem_inter.mp he).1,by
        simpa only [ready,hAnswer,Option.elim_some,decide_eq_true_eq,FrontierInput.bypasses,
          FrontierInput.physicalLeft,FrontierInput.physicalRight,hL,hR] using (mem_inter.mp he).2⟩
    rcases expanded_mem_iff.mp hi with ⟨D,hD,hEq⟩ | ⟨e,he,hI,hEq⟩
    · obtain ⟨v,hv⟩ := f.quotient.member_exists D hD
      have hv' : v ∈ f.quotient.terminalMask := by
        have hn : D.card ≠ 1 := by
          intro h
          obtain ⟨w,rfl⟩ := card_eq_one.mp h
          have hs : p.ranks.shore i = {originalVertex p.a.G p.a.heavyLabels w} :=
            hEq.symm.trans (p.a.extended_singleton w)
          obtain h | h := (mem_filter.mp hTests).2.1
          · simp [hs] at h
          · obtain ⟨j,_,hj⟩ := mem_image.mp h
            have he := singleton_injective (hj.trans hs)
            exact middleVertex_not_original _ _ _ _ _ he
        have hNon := f.partition.nonempty D hD
        have hG : 1 < D.card := by have := card_pos.mpr hNon; omega
        exact mem_filter.mpr ⟨mem_univ _,hv.symm ▸ hG⟩
      have hr : (Removal.cluster D : Removal p.a.G p.a.heavyLabels).physical = p.physical i := by
        unfold physical
        rw [← hEq,originalPart_extended]
        rfl
      refine findEdge (.cluster D) hEq hr ?_
      have h := f.comparison_bypasses_cluster B hB v hv'
      change familyMember F v = D at hv
      dsimp only [ChosenFrontier.quotient,FrontierInput.canonicalQuotient,f] at h
      rw [hv] at h
      exact h
    · have hp : (Removal.subdivision e he : Removal p.a.G p.a.heavyLabels).physical = p.physical i := by
        unfold physical
        rw [← hEq,originalPart_middle e he]
        rfl
      exact findEdge (.subdivision e he) hEq hp (f.comparison_bypasses_subdivision B hB e he hI)

theorem comparison_from_frontier
    (hPivot : Nonempty p.Family.Rep → ∃ (pivot : p.Family.Rep) (flip : Bool)
      (hMax : ∀ r b, (p.Family.family.choice r b).right.card ≤ (p.Family.family.choice pivot flip).right.card),
      p.ranks = p.Family.rankByPivot pivot flip hMax)
    {F : Finset (Shore p.a.G)} (hF : p.a.G.frontier p.a.d p.a.C p.a.X p.a.table F)
    (B : Edges p.a.G) (hB : p.a.G.joinsFrontier p.a.C p.a.X F B)
    (hAllow : expandedMembers p.a.G p.a.heavyLabels p.a.C F ⊆ p.a.allowed p.guess) :
    ∃ U L, p.routes.fallback ∉ U ∧ p.routes.network.Walk U p.routes.source p.routes.sink L ∧
      (∀ j ∈ U, p.routes.network.enabled j = true) ∧
      (∑ j ∈ U, p.routes.network.spend j) ≤ (⟨p.a,F,hF,B⟩ : ChosenFrontier).budget := by
  let f : ChosenFrontier := ⟨p.a,F,hF,B⟩
  obtain ⟨l,hW,he,hA⟩ := p.interval_cover_of_frontier hAllow (expanded_partition f.partition p.a.heavy_inside)
  let M := B.image (fun e => e.castSucc)
  have hSorted : l.Pairwise (fun i j => p.order.start i < p.order.start j) := by
    apply hW.indices_disjoint.imp_of_mem
    intro i j hi hj h
    exact (hW.contains hi).2.1.trans_le h
  have hLive : ∀ i ∈ l.filter p.routes.demand, ∃ e ∈ M, p.routes.works i e = true := by
    intro i hi
    have hm := List.mem_filter.mp hi
    have hCut : p.ranks.shore i ∈ expandedMembers p.a.G p.a.heavyLabels p.a.C F :=
      he ▸ mem_image_of_mem _ (List.mem_toFinset.mpr hm.1)
    obtain ⟨e,hE,hReady⟩ := p.comparison_ready hF B hB hCut hm.2
    exact ⟨e.castSucc,mem_image_of_mem _ hE,by simpa only [SegmentRoutes.works,readyMem,Fin.lastCases_castSucc] using hReady⟩
  have hSep {i j : p.Column} (hi : i ∈ l) (hj : j ∈ l)
      (h : p.order.start i < p.order.start j) : p.order.finish i ≤ p.order.start j := by
    obtain ⟨u,hu⟩ := List.mem_iff_get.mp hi
    obtain ⟨v,hv⟩ := List.mem_iff_get.mp hj
    have hIJ : u < v := by
      rcases lt_trichotomy u v with h | h' | h'
      · exact h
      · exact (h.ne (congrArg p.order.start (hu.symm.trans (h' ▸ hv)))).elim
      · have hh := List.pairwise_iff_get.mp hSorted v u h'
        rw [hu,hv] at hh
        exact (h.asymm hh).elim
    have hh := List.pairwise_iff_get.mp hW.indices_disjoint u v hIJ
    rwa [hu,hv] at hh
  have hCons (e : p.routes.Memory) {i j k : p.Column}
      (hi : i ∈ l.filter p.routes.demand) (hj : j ∈ l.filter p.routes.demand) (hk : k ∈ l.filter p.routes.demand)
      (hij : p.order.start i < p.order.start j) (hjk : p.order.start j < p.order.start k)
      (hL : p.routes.works i e = true) (hR : p.routes.works k e = true) : p.routes.works j e = true := by
    have hi' := List.mem_filter.mp hi
    have hj' := List.mem_filter.mp hj
    have hk' := List.mem_filter.mp hk
    refine Fin.lastCases ?_ (fun e => ?_) e hL hR
    · intro h _
      have hn := p.routes.no_empty i
      rw [hn] at h
      contradiction
    · intro h h'
      change p.readyMem i e.castSucc = true at h
      change p.readyMem k e.castSucc = true at h'
      rw [readyMem,Fin.lastCases_castSucc] at h h'
      change p.readyMem j e.castSucc = true
      rw [readyMem,Fin.lastCases_castSucc]
      exact p.consecutive_selected hPivot (hSep hi'.1 hj'.1 hij) (hSep hj'.1 hk'.1 hjk) hi'.2 hj'.2 hk'.2 e h h'
  obtain ⟨Cover⟩ := choose_bypass_cover p.order.start (fun e i => p.routes.works i e = true)
    M (l.filter p.routes.demand) (hSorted.filter _) hLive hCons
  obtain ⟨U,L,hNo,hRoute,hOK,hCost⟩ := p.routes.comparison_from_blocks l hW hA M Cover
  refine ⟨U,L,hNo,hRoute,hOK,hCost.trans_eq ?_⟩
  have hBase := p.base_sum l.toFinset F hF B he
  rw [List.sum_toFinset _ hW.nodup] at hBase
  have hLabels : (∑ e ∈ M,p.routes.label e) = p.a.G.cost p.a.d B := by
    rw [sum_image (Fin.castSucc_injective _).injOn]
    apply sum_congr rfl
    intro e _
    change Fin.lastCases 0 p.a.d e.castSucc = p.a.d e
    rw [Fin.lastCases_castSucc]
  rw [hLabels]
  change (l.map p.score).sum + _ = _
  rw [hBase]
  rfl

end WeightedECSS.Frontier.FrontierRoutes
