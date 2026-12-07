-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.NativeLayout.Catalog
import ViveProofs.Packages.Declarations
import ViveProofs.Cost.KeyRequests.Layouts

/-! Native layout and structural key dependencies for linked packages.
    Every retained record is covered by a source catalog that is
    represented by its schemas in the link. Paths of nominal parameter transfers stay
    in that catalog, so no global package ranking is necessary. -/
namespace ViveProofs.Packages.NativeLayout
open Vive.Core
open Cost.NativeLayout (Profile)
open Declarations (Images supplied)
open Vive.Compiler.Package (LinkRequest Placement link)

def Catalogs (us : Images) := Covered (supplied us)

def Publishers (us : Images) := ∀ u ∈ us, ∃ rs, Publisher u rs ∧ Cost.Inline.Includes rs (supplied us)

theorem Publishers.catalogs (us : Publishers units) (ok : link units = .ok p) : Catalogs units := by
  have files := Declarations.linked ok
  intro r m
  obtain ⟨u,mem,_,source_⟩ := files.source (x := r) (by rwa [files.order])
  obtain ⟨rs,⟨src,local_⟩,sub⟩ := us u mem
  exact ⟨rs,r,src,local_ source_,rfl,sub⟩

theorem linked (src : Catalogs us) (done : link us = .ok p) : Profile p.records := by
  have files := Declarations.linked done
  exact Covered.profile (by rw [files.order];exact src) files.distinct

theorem placement (src : Profile p.records)
    (built : Placement.prepare p exports trusted summaries objects archive closed selection separate shareRows = .ok l) :
    Profile l.workers.graph.records := by
  obtain ⟨_,_,origin⟩ := (Layout.derived built).sources
  rw [origin.renamed]
  have ok := src.selected origin.selected
  exact ok

theorem placed {req : LinkRequest} (src : Catalogs us) (done : Receipts.before req us = .ok l) :
    Profile l.workers.graph.records := by
  obtain ⟨_,run,plan⟩ := Result.bind_ok done
  exact placement (linked src run) plan

theorem make_iff (src : Catalogs us) (done : link us = .ok p) (roots : List Ty) :
    (∃ l, Native.Layout.make p roots = .ok l) ↔ Native.Layout.Complete p.records roots :=
  (linked src done).make_iff roots

theorem placed_iff {req : LinkRequest} (src : Catalogs us) (done : Receipts.before req us = .ok p) (roots : List Ty) :
    (∃ l, Native.Layout.make p.workers.graph roots = .ok l) ↔ Native.Layout.Complete p.workers.graph.records roots :=
  (placed src done).make_iff roots

theorem keys_iff (src : Catalogs us) (done : link us = .ok p) (items : List ProcInstance) :
    (∃ keys, KeyLower.requests p items = .ok keys) ↔ Cost.KeyRequests.Ready p items :=
  let profile := linked src done
  Cost.KeyRequests.layouts_iff profile.growth profile.layouts
theorem compile_iff {req : LinkRequest} (lib : Preparation.Law) (src : Catalogs us) :
    (∃ out, req.compile us = .ok out) ↔ Declarations.Accepted req us :=
  Declarations.criterion_of_growth lib fun _ done => (linked src done).growth

end ViveProofs.Packages.NativeLayout
