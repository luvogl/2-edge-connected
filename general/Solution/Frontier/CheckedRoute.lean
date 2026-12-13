module

public import Solution.Frontier.DecodedRoute
import Mathlib.Tactic

/-! The selected stops provide exactly the deficient-cut tests needed by
the physical quotient. Their purchase is paid for by the route. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS.Frontier.FrontierRoutes
open Graph

variable (p : FrontierRoutes) (R : p.RouteResult)

@[expose] def transport {F D : Shore p.a.Expanded}
    (h : F = D) (b : (p.a.detects F).Split) : (p.a.detects D).Split :=
  Eq.rec (motive := fun D _ => (p.a.detects D).Split) b h

lemma transport_left {F D : Shore p.a.Expanded}
    (h : F = D) (b : (p.a.detects F).Split) : (p.transport h b).left = b.left := by
  cases h
  rfl

lemma transport_right {F D : Shore p.a.Expanded}
    (h : F = D) (b : (p.a.detects F).Split) : (p.transport h b).right = b.right := by
  cases h
  rfl

lemma transport_reply {F D : Shore p.a.Expanded} (h : F = D) (b : (p.a.detects F).Split)
    (hb : (p.a.detects F).reply = some b) : (p.a.detects D).reply = some (p.transport h b) := by
  cases h
  exact hb

private lemma selected_stop_of_label (e : E p.a.G) (he : e ∈ p.selectedBypasses R.mask) :
    ∃ i ∈ p.routes.visited R.mask, p.need i = true ∧ p.ready i e = true := by
  have h : e.castSucc ∈ p.routes.installed R.mask := (mem_filter.mp he).2
  obtain ⟨j,hj,hJ⟩ := mem_image.mp h
  obtain ⟨hj,hChange⟩ := mem_filter.mp hj
  have hOn := R.enabled _ ((mem_filter.mp hj).2)
  change p.routes.rawEnabled (p.routes.code.symm (p.routes.code (.inl j))) = true at hOn
  rw [Equiv.symm_apply_apply] at hOn
  change p.routes.stepEnabled j = true at hOn
  have hOK := (Bool.and_eq_true_iff.mp hOn).2
  have hNeed : p.need j.1 = true := by
    by_contra hn
    have hh := Bool.eq_false_of_not_eq_true hn
    simp only [SegmentRoutes.stepEnabled,hh,Bool.false_eq_true,ite_false,decide_eq_true_eq] at hOK
    exact hChange hOK
  simp only [SegmentRoutes.stepEnabled,hNeed,ite_true] at hOK
  have hWorks : p.ready j.1 e = true := by
    change p.readyMem j.1 j.2.2 = true at hOK
    rw [hJ,readyMem,Fin.lastCases_castSucc] at hOK
    exact hOK
  exact ⟨j.1,mem_image_of_mem _ hj,hNeed,hWorks⟩

private lemma selected_bypass_origin (e : E p.a.G) (he : e ∈ (p.decoded R).boughtBypasses) :
    ∃ (r : Removal p.a.G p.a.heavyLabels) (b : p.a.RemovalCut r),
      r.expanded ∈ (p.decoded R).expanded ∧ e ∈ p.a.bypasses r b := by
  obtain ⟨i,hi,hNeed,hReady⟩ := p.selected_stop_of_label R e he
  have hD : p.ranks.shore i ∈ p.selectedExpanded R.mask := mem_image_of_mem _ hi
  obtain ⟨r,hEq,_⟩ := p.selected_removal (p.selected_are_possible R hD)
  cases h : p.inspected i with
  | none => simp [need,h] at hNeed
  | some b =>
    let b' : p.a.RemovalCut r := p.transport hEq.symm b
    have hL : b'.left = b.left := p.transport_left hEq.symm b
    have hR : b'.right = b.right := p.transport_right hEq.symm b
    have hD' : r.expanded ∈ (p.decoded R).expanded := hEq.symm ▸ (p.decoded_expanded R ▸ hD)
    refine ⟨r,b',hD',?_⟩
    simpa only [ready,h,Option.elim_some,decide_eq_true_eq,FrontierInput.bypasses,FrontierInput.physicalLeft,
      FrontierInput.physicalRight,hL,hR] using hReady

private lemma selected_deficiency (r : Removal p.a.G p.a.heavyLabels)
    (hD : r.expanded ∈ (p.decoded R).expanded)
    (hKind : (∃ v ∈ (p.decoded R).quotient.terminalMask, r = .cluster ((p.decoded R).quotient.member v)) ∨
      (∃ e, ∃ h : e ∈ p.a.heavyLabels, e ∈ (p.decoded R).quotient.inter ∧ r = .subdivision e h))
    (b : p.a.RemovalCut r) (hb : (p.a.detects r.expanded).reply = some b) :
    ((p.decoded R).boughtBypasses ∩ p.a.bypasses r b).Nonempty ∨ p.a.usesVirtual r b := by
  obtain ⟨i,hi,hEq⟩ := mem_image.mp ((p.decoded_expanded R).symm ▸ hD)
  have hAllow : r.expanded ∈ p.a.allowed p.guess := hEq ▸ p.selected_are_allowed R (mem_image_of_mem _ hi)
  have hCard : 1 < r.expanded.card ∨ r.expanded ∈ p.a.artificialStops := by
    rcases hKind with ⟨v,hv,rfl⟩ | ⟨e,he,_,rfl⟩
    · exact Or.inl ((mem_filter.mp hv).2.trans_le (p.physical_card_le_expanded _))
    · exact Or.inr ((subdivision_stop_mem he).mpr (mem_univ _))
  have hTest : r.expanded ∈ p.a.tested p.guess := mem_filter.mpr ⟨hAllow,hCard,by rw [hb]; rfl⟩
  let b' : (p.a.detects (p.ranks.shore i)).Split := p.transport hEq.symm b
  have hIF : p.inspected i = some b' := by
    unfold inspected
    rw [ite_eq_left (hEq.symm ▸ hTest)]
    exact p.transport_reply hEq.symm b hb
  have hPhys : p.physical i = r.physical := by
    unfold physical
    rw [hEq]
    cases r
    · exact originalPart_extended _
    · exact originalPart_middle _ _
  have hL : b'.left = b.left := p.transport_left hEq.symm b
  have hR : b'.right = b.right := p.transport_right hEq.symm b
  by_cases hV : p.a.usesVirtual r b
  · exact Or.inr hV
  · apply Or.inl
    have hNeed : p.need i = true := by
      simpa only [need,hIF,Option.elim_some,decide_eq_true_eq,usesVirtual,hPhys,hL,
        FrontierInput.usesVirtual,FrontierInput.physicalLeft] using hV
    obtain ⟨l,hW,he,_,hp⟩ := p.routes.successful_route R.noFallback R.walk R.enabled
    have hm : i ∈ l := List.mem_toFinset.mp (he.symm ▸ hi)
    obtain ⟨j,hj,hUse⟩ := hp i hm hNeed
    have hn : j ≠ Fin.last p.a.G.m := fun he => by
      have hh := p.routes.no_empty i
      rw [he,hh] at hUse
      contradiction
    let e : E p.a.G := j.castLT (by
      have h : j.val < p.a.G.m+1 := j.isLt
      have hn' : j.val ≠ p.a.G.m := fun he => hn (Fin.ext he)
      omega)
    have hEqe : e.castSucc = j := Fin.ext rfl
    have hCost : e ∈ (p.decoded R).boughtBypasses :=
      mem_filter.mpr ⟨mem_univ _,hEqe.symm ▸ hj⟩
    have hw : p.ready i e = true := by
      change p.readyMem i j = true at hUse
      rw [← hEqe,readyMem,Fin.lastCases_castSucc] at hUse
      exact hUse
    refine ⟨e,mem_inter.mpr ⟨hCost,?_⟩⟩
    simpa only [ready,hIF,Option.elim_some,decide_eq_true_eq,FrontierInput.bypasses,FrontierInput.physicalLeft,
      FrontierInput.physicalRight,hL,hR] using hw

theorem decoded_purchase :
    ∃ B, MachineSelective.runs (p.decoded R).request (setWord B) ∧
      p.a.G.statePurchase p.a.C p.a.X ((p.decoded R).physicalPurchase B) ∧
      p.a.G.cost p.a.d ((p.decoded R).physicalPurchase B) ≤ (p.decoded R).budget :=
  (p.decoded R).finish_detected (p.selected_bypass_origin R) (p.selected_deficiency R)

end WeightedECSS.Frontier.FrontierRoutes
