-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.NativeLayout.Reader

/-! The final linker checks the union of actual record declarations.
    Its growth and inline-layout obligations hold for any accepted
    images. Source admissions additionally ensure that C products and
    open interfaces use separate lexical declaration forms. -/
namespace ViveProofs.Packages.NativeLayout
open Vive.Core
open Cost.NativeLayout (Profile Separate)
open Declarations (Images)
open Vive.Compiler.Package (LinkRequest link admit admitSources)
open Diagnostics.Editor (Returned)

theorem declaration_pass (ran : link units = .ok g) :
    ∃ sorted, Check.checkDeclarations {records := g.records,procs := []} (concreteImage := true) = .ok sorted := by
  obtain ⟨_,merged,_⟩ := Result.bind_ok ran
  rw [(Loaded.supplied ran merged).records]
  exact Loaded.validated ran merged

private theorem included (same : List.Perm rs ts) : Cost.Inline.Includes rs ts := (same.map _).subset

theorem linked_growth (done : link us = .ok graph) : Typing.Nominals.Admitted graph.records := by
  obtain ⟨_,check_⟩ := declaration_pass done
  have same := Check.declaration_records check_
  have unique := (Declarations.linked done).distinct
  refine Records.Catalog.Covered.admitted ?_ unique
  intro r m
  exact ⟨_,Records.Catalog.declared check_,Check.records_admitted check_,.of_includes unique (included same),
    List.mem_map_of_mem (same.symm.subset m)⟩

theorem linked_inline (done : link us = .ok graph) : Cost.Inline.Layouts graph.records := by
  obtain ⟨_,check_⟩ := declaration_pass done
  obtain ⟨_,ok⟩ := Check.records_checked check_
  exact Cost.Inline.records ok

theorem linked_keys (done : link us = .ok graph) (items : List ProcInstance) :
    (∃ keys, KeyLower.requests graph items = .ok keys) ↔ Cost.KeyRequests.Ready graph items :=
  Cost.KeyRequests.layouts_iff (linked_growth done) (linked_inline done)

theorem compilation {request : LinkRequest} (lib : Preparation.Law) (us : Images) :
    (∃ out, request.compile us = .ok out) ↔ Declarations.Accepted request us :=
  Declarations.criterion_of_growth lib (fun _ run => linked_growth run)

def SourceForms (us : Images) := ∀ u ∈ us, Separate u.records

theorem issued (ok : admit identity modules deps prev origins hidden refine_ edits symbols = .ok product) :
    Separate product.image.records := by
  obtain ⟨_,source,sub⟩ := publisher ok
  exact fun _ m => source.profile.products _ (sub m)

theorem loaded (ran : Returned (admitSources req deps old overlay) s a t) :
    Separate a.product.image.records := issued (Loader.admitted_product ran)

theorem SourceForms.reopened (h : SourceForms us) : SourceForms (us.map Codec.image) := by
  intro _ m
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
  exact h u mem

theorem source_catalog (lexical : SourceForms us) (done : link us = .ok graph) : Catalogs us := by
  obtain ⟨sorted,checked_⟩ := declaration_pass done
  have same := Check.declaration_records checked_
  have files := Declarations.linked done
  have forms : Separate graph.records := by
    intro r m
    obtain ⟨u,mem,_,hit⟩ := files.source m
    exact lexical u mem r hit
  have source : Declared sorted := ⟨_,_,_,checked_,forms⟩
  have full : Covered graph.records :=
    fun r m => ⟨sorted,r,source,same.symm.subset m,rfl,included same⟩
  rw [files.order] at full
  exact full

theorem linked_profile (lexical : SourceForms us) (done : link us = .ok graph) : Profile graph.records :=
  linked (source_catalog lexical done) done

theorem native_profile {req : LinkRequest} (lexical : SourceForms us) (done : Receipts.before req us = .ok plan) :
    Profile plan.workers.graph.records := by
  obtain ⟨_,load_,_⟩ := Result.bind_ok done
  exact placed (source_catalog lexical load_) done

theorem layout_iff {req : LinkRequest} (lexical : SourceForms us) (done : Receipts.before req us = .ok plan) (roots : List Ty) :
    (∃ l, Native.Layout.make plan.workers.graph roots = .ok l) ↔ Native.Layout.Complete plan.workers.graph.records roots :=
  (native_profile lexical done).make_iff roots
theorem SourceForms.push (prior : SourceForms deps) (run : Returned (admitSources req imports old overlay) s a t) :
    SourceForms (a.product.image :: deps) := List.forall_mem_cons.mpr ⟨loaded run,prior⟩

theorem loaded_layout {request : LinkRequest} (prior : SourceForms deps)
    (run : Returned (admitSources req deps old overlay) s a t)
    (placed_ : Receipts.before request (a.product.image :: deps) = .ok plan) (roots : List Ty) :
    (∃ layout, Native.Layout.make plan.workers.graph roots = .ok layout) ↔ Native.Layout.Complete plan.workers.graph.records roots :=
  layout_iff (prior.push run) placed_ roots

end ViveProofs.Packages.NativeLayout
