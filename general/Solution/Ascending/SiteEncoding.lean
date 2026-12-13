module

public import Solution.Ascending.ClimbInput
public import Solution.Ascending.SitePaths
import Solution.Ascending.MergerExternal
import Solution.Ascending.SiteSplitEncoding
import Solution.Ascending.WorkingBridgeEncoding
import Solution.Ascending.EligibilityEncoding
import all Solution.Graph.DenseComponentEncoding
import Solution.Graph.ShoreMaskEncoding
import Solution.Graph.ShoreEncoding
import Mathlib.Tactic

/-! Encode the working paths of a purchase site while retaining physical
labels for the band record. -/

public section
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable

namespace WeightedECSS
open Graph

structure SiteInput where
  x : AscendingInput
  i : Fin x.p.count
  t : Trace x.G
  C : Shore x.G
  ready : x.climb.ready t i.val
  parent : C ∈ x.climb.parts (i.val+1)

@[reducible, expose] def SiteInput.site (d : SiteInput) : Climb.PurchaseSite :=
  ⟨d.x.G,d.x.climb,d.t,d.i.val,d.C,d.ready,d.parent⟩

@[expose] def SiteInput.word (d : SiteInput) : Word :=
  frameWord d.x.context (frameWord (List.replicate d.i.val true)
    (frameWord (setWord d.C) (setWord (d.t.entry d.i.val))))

def siteIndex : WordQuery SiteInput.word (fun d => List.replicate d.i.val true) :=
  (WordQuery.id SiteInput.word).right.left

def siteShore : WordQuery SiteInput.word (fun d => setWord d.C) :=
  (WordQuery.id SiteInput.word).right.right.left

def siteEntry : WordQuery SiteInput.word (fun d => setWord d.site.A) :=
  (WordQuery.id SiteInput.word).right.right.right

def siteGraph : WordQuery SiteInput.word (fun d => graphWord d.x.G) :=
  (WordQuery.id SiteInput.word).left.climbGraph (x := SiteInput.x)

def siteGuide : WordQuery SiteInput.word (fun d => guideWord d.x.g) :=
  (WordQuery.id SiteInput.word).left.climbGuide (x := SiteInput.x)

def siteOldRow : WordQuery SiteInput.word (fun d => d.x.climb.bandRow d.i.val) :=
  ((WordQuery.id SiteInput.word).left.climbRows (x := SiteInput.x)).bandRowAt
    (fun d => d.i.isLt.trans (Nat.lt_succ_self _)) siteIndex

def siteNextRow : WordQuery SiteInput.word (fun d => d.x.climb.bandRow (d.i.val+1)) :=
  ((WordQuery.id SiteInput.word).left.climbRows (x := SiteInput.x)).bandRowAt
    (G := fun d : SiteInput => d.x.G) (a := fun d : SiteInput => d.x.climb)
    (j := fun d : SiteInput => d.i.val+1) (fun d => Nat.add_lt_add_right d.i.isLt 1)
    (WordQuery.nextTicks (k := fun d : SiteInput => d.i.val) siteIndex)

def siteExternal : WordQuery SiteInput.word (fun d => setWord d.site.X) :=
  let raw := WordQuery.id SiteInput.word
  let now := (raw.left.climbRows (x := SiteInput.x)).bandNowAt
    (fun d => Nat.add_lt_add_right d.i.isLt 1) siteIndex
  (siteGraph.pair (siteShore.pair (now.pair siteOldRow))).mapOutput Machine.externalMask
    (fun d => Machine.runs_externalMask d.x.climb d.i.val d.C d.x.valid d.parent)

private def siteReserve : WordQuery SiteInput.word (fun d => setWord (d.x.climb.reserve d.i.val d.site.A)) :=
  let raw := WordQuery.id SiteInput.word
  let bands := (siteIndex.nextTicks.nextTicks.pair
    (siteGraph.pair ((raw.left.climbPrice (x := SiteInput.x)).pair raw.left.right.right.right.right.left))).mapOutput
    Machine.bandTable (fun d => Machine.runs_bandTable d.x.climb (d.i.val+2))
  (siteGraph.pair (siteEntry.pair (siteIndex.pair bands))).mapOutput Machine.reserveMask
    (fun d => Machine.runs_reserveMask d.x.climb d.i.val d.site.A)

private def siteOld : WordQuery SiteInput.word (fun d => setWord d.site.old) :=
  (siteGraph.pair (siteGuide.pair (siteEntry.pair siteReserve))).mapOutput Machine.exposedBridgeMask
    (fun d => Machine.runs_exposedBridgeMask d.x.G d.x.g d.site.A (d.x.climb.reserve d.i.val d.site.A))

private def siteInside : WordQuery SiteInput.word (fun d => setWord d.site.inside) :=
  siteEntry.diffMask siteOld

private def SiteInput.dense (d : SiteInput) : DenseInput := ⟨d.x.G,d.site.inside,d.site.n_pos⟩

private def denseData : WordQuery SiteInput.word (fun d => d.dense.rootsWord) :=
  (siteGraph.pair siteInside).pipe (prepareRoots.reindex SiteInput.dense)

private theorem project_roots_eq (c : Climb.PurchaseSite) : c.G.projectShore (c.G.componentRoots c.inside) c.C = c.scope := by
  ext v
  let r := c.G.shoreVertex (c.G.componentRoots c.inside) v
  have hr := c.G.shoreVertex_mem (c.G.componentRoots c.inside) v
  have hv : c.vertex r = v := by
    change c.G.shoreIndex (c.G.componentRoots c.inside) (c.G.componentRoots_pos c.inside c.n_pos) (c.G.componentRoot c.inside r) = v
    rw [(componentRoot_fixed_iff _ _ _).mpr hr,c.G.shoreIndex_shoreVertex]
  change v ∈ c.G.projectShore (c.G.componentRoots c.inside) c.C ↔ v ∈ c.scope
  simp only [projectShore,mem_filter,mem_univ,true_and]
  exact (c.in_scope r).symm.trans (by rw [hv])

def siteWorkingGraph : WordQuery SiteInput.word (fun d => graphWord d.site.Q) :=
  denseData.pipe (denseGraphQuery.reindex SiteInput.dense)

def siteScope : WordQuery SiteInput.word (fun d => setWord d.site.scope) :=
  (denseData.right.pair siteShore).mapOutput Machine.projectShoreMask fun d => by
    simpa only [SiteInput.dense,project_roots_eq d.site] using
      Machine.runs_projectShoreMask d.x.G (d.x.G.componentRoots d.site.inside) d.C

def siteScopedGraph : WordQuery SiteInput.word (fun d => graphWord d.site.scopedGraph) :=
  (siteWorkingGraph.pair siteScope).mapOutput Machine.shoreGraphWord (fun d => Machine.runs_shoreGraphWord _ _ d.site.scope_pos)

def siteFixed : WordQuery SiteInput.word (fun d => setWord d.site.fixed) :=
  siteWorkingGraph.internalMask (G := fun d : SiteInput => d.site.Q) siteOld siteScope

def siteDiscard : WordQuery SiteInput.word (fun d => setWord d.site.discard) :=
  (siteGraph.pair (siteShore.pair (siteEntry.pair (siteOld.pair denseData.left.right)))).pipe
    (Climb.PurchaseSite.readSiteSplits.reindex SiteInput.site)

end WeightedECSS
