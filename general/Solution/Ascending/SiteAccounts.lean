module

public import Solution.Ascending.SiteEncoding
public import Solution.Ascending.SmallPurchase
import all Solution.Ascending.BandChildCount
import all Solution.Ascending.EligibilityEncoding
import all Solution.Ascending.SavingEncoding
import Solution.Optimization.RationalQueries
import Mathlib.Tactic

/-! Test whether the small purchase needs temporary splits by summing the
exact rational accounts of the distinct children. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

private def SiteInput.countData (d : SiteInput) : CountData := ⟨d.x.G,d.x.climb,d.i.val,d.C⟩

private def countContext : WordQuery SiteInput.word (fun d => d.countData.input) :=
  siteGraph.pair (siteOldRow.pair siteShore)

def siteChildren : WordQuery SiteInput.word (fun d => natWord d.site.kids.card) :=
  countContext.pipe (countChildren.reindex SiteInput.countData)

private def SiteInput.accountContext (d : SiteInput) : Word :=
  frameWord d.countData.input (frameWord (guideWord d.x.g) (setWord (d.x.climb.rest (d.i.val+1))))

private def accountsContext : WordQuery SiteInput.word SiteInput.accountContext :=
  countContext.pair (siteGuide.pair siteNextRow.left)

private abbrev AccountVertex := (d : SiteInput) × V d.x.G

private def accountVertexWord (v : AccountVertex) : Word :=
  frameWord (List.replicate v.2.val true) v.1.accountContext

private def AccountVertex.slackData (v : AccountVertex) : EligibilityData :=
  ⟨v.1.x.G,v.1.x.climb,v.1.x.g,rfl,v.1.i.val,v.1.x.climb.partAt v.1.i.val v.2⟩

private def childSlackData : WordQuery accountVertexWord (fun v => v.slackData.input) :=
  let raw := WordQuery.id accountVertexWord
  let old := raw.right.left.right.left
  let child := old.bandPartAt (v := fun v : AccountVertex => v.2) raw.left
  raw.right.left.left.pair (raw.right.right.left.pair (child.pair (old.left.pair raw.right.right.right)))

private def localAccount (v : AccountVertex) : ℚ :=
  v.slackData.halfSlack + v.1.x.G.cost v.1.x.g (v.1.x.G.internal (v.1.x.climb.rest v.1.i.val) v.slackData.S)

private def accountTerm (v : AccountVertex) : ℚ :=
  if v.1.countData.canonical v.2 then localAccount v else 0

private def accountTermQuery : WordQuery accountVertexWord (fun v => ratWord (accountTerm v)) :=
  let raw := WordQuery.id accountVertexWord
  let data := childSlackData
  let child := data.right.right.left
  let inside := data.left.internalMask (G := fun v : AccountVertex => v.1.x.G) data.right.right.right.left child
  let mass := inside.guideSum (G := fun v : AccountVertex => v.1.x.G) data.right.left
  let account := (data.pipe (halfSlackQuery.reindex AccountVertex.slackData)).addRat mass
  let chosen := (raw.left.pair raw.right.left).pipe (countVertexBit.reindex (fun v : AccountVertex =>
    (⟨v.1.countData,v.2⟩ : CountVertex)))
  (chosen.choose account (WordQuery.const accountVertexWord (ratWord 0))).castOutput fun v => by
    by_cases h : v.1.countData.canonical v.2 <;> simp only [h,accountTerm,localAccount,
      decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,AccountVertex.slackData]

private def siteU (d : SiteInput) : ℚ := ∑ u : V d.x.G, accountTerm ⟨d,u⟩

private theorem siteU_cast (d : SiteInput) : (siteU d : ℝ) = d.x.climb.U d.i.val d.C := by
  let a := d.x.climb
  let x := d.countData
  let P := (univ : Shore d.x.G).filter x.canonical
  change (siteU d : ℝ) = ∑ v ∈ x.a.kids x.j x.C, x.a.account x.j v
  rw [← x.image_eq,sum_image x.canonical_inj,siteU,Rat.cast_sum]
  have he (u : V d.x.G) : ((accountTerm ⟨d,u⟩ : ℚ) : ℝ) =
      if x.canonical u then a.account d.i.val (a.partAt d.i.val u) else 0 := by
    by_cases h : x.canonical u
    · rw [ite_eq_left h]
      have h' : d.countData.canonical u := h
      simp only [accountTerm,ite_eq_left h',localAccount,Rat.cast_add,
        EligibilityData.halfSlack_cast,AccountVertex.slackData,Climb.account,Climb.insideMass,
        Graph.cost,Graph.mass,Rat.cast_sum,a,AscendingInput.climb,realPoint]
    · have h' : ¬ d.countData.canonical u := h
      simp only [accountTerm,ite_eq_right h,ite_eq_right h',Rat.cast_zero]
  calc
    _ = ∑ u : V d.x.G, if x.canonical u then a.account d.i.val (a.partAt d.i.val u) else 0 :=
      sum_congr rfl fun u _ => he u
    _ = ∑ u ∈ (univ : Shore d.x.G).filter x.canonical, a.account d.i.val (a.partAt d.i.val u) :=
      (sum_filter (s := (univ : Shore d.x.G)) (fun u => x.canonical u)
        (fun u => a.account d.i.val (a.partAt d.i.val u))).symm
    _ = _ := rfl

private def siteUQuery : WordQuery SiteInput.word (fun d => ratWord (siteU d)) :=
  sumRationalEntries (fun d u => accountTerm ⟨d,u⟩)
    ((siteGraph.vertexTicks (G := fun d : SiteInput => d.x.G)).pair accountsContext) accountTermQuery

private def SiteInput.parentSlack (d : SiteInput) : EligibilityData :=
  ⟨d.x.G,d.x.climb,d.x.g,rfl,d.i.val,d.C⟩

private def parentSlackQuery : WordQuery SiteInput.word (fun d => ratWord d.parentSlack.halfSlack) :=
  (siteGraph.pair (siteGuide.pair (siteShore.pair (siteOldRow.left.pair siteNextRow.left)))).pipe
    (halfSlackQuery.reindex SiteInput.parentSlack)

def siteExceptional : WordQuery SiteInput.word (fun d => [decide d.site.exceptional]) :=
  let threshold := WordQuery.const SiteInput.word (ratWord rho)
  let high := threshold.lessRat siteUQuery
  let slack := threshold.lessRat parentSlackQuery
  let whole := siteShore.equalMaskBit (siteGraph.vertexTicks (G := fun d : SiteInput => d.x.G)).univMask
  (high.orBit (slack.orBit whole)).castOutput fun d => by
    simp only [← Bool.decide_or,Climb.PurchaseSite.exceptional]
    congr 1
    apply decide_eq_decide.mpr
    have hSlack : (d.parentSlack.halfSlack : ℝ) = d.x.G.halfSlack (realPoint d.x.g) d.C :=
      d.parentSlack.halfSlack_cast
    rw [← siteU_cast d,← hSlack,Rat.cast_lt,Rat.cast_lt]

end WeightedECSS
