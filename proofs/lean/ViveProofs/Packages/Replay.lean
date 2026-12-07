-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Names
import ViveProofs.Packages.Plans
import ViveProofs.Packages.Replay.Workers
import ViveProofs.Packages.Replay.Archives

/-! VC-012/017/019. Editing independent declarations preserves the
    complete native link plan. Its source read list determines which
    bodies to retain across revisions. Metadata and imported effect summaries
    also participate in the request. -/
namespace ViveProofs.Packages.Replay
open Vive.Core Vive.Compiler.Package

variable {separate : Std.HashSet String}

abbrev EffectsAgree (x y : Layout.Summaries) := ∀ n : String, x[n]? = y[n]?

variable {l : Placement} {p q : Checked} {x y : Layout.Summaries}
  {optimize : Bool} {dirs : Option (List (String × String))} {o : RecipeOptions}

namespace EffectsAgree
variable (h : EffectsAgree x y)
include h

theorem part : l.part ⟨x,optimize,dirs,separate⟩ = l.part ⟨y,optimize,dirs,separate⟩ := by
  funext copies member n
  unfold Placement.part Placement.partFrom Placement.definition
  have policy : RecipeOptions.external ⟨x,optimize,dirs,separate⟩ = RecipeOptions.external ⟨y,optimize,dirs,separate⟩ := rfl
  simp only [RecipeOptions.inlineCalls,policy,h]

theorem worker : buildWorker l ⟨x,optimize,dirs,separate⟩ = buildWorker l ⟨y,optimize,dirs,separate⟩ := by
  funext member
  simp only [buildWorker,workerFrom,h.part]
  rfl

theorem link : l.link es ⟨x,optimize,dirs,separate⟩ = l.link es ⟨y,optimize,dirs,separate⟩ := by
  have wrapper : buildWrapper l ⟨x,optimize,dirs,separate⟩ = buildWrapper l ⟨y,optimize,dirs,separate⟩ := rfl
  have host : buildHost l ⟨x,optimize,dirs,separate⟩ = buildHost l ⟨y,optimize,dirs,separate⟩ := by
    funext entry
    unfold buildHost hostFrom
    rw [h.worker,wrapper]
  unfold Placement.link Placement.builders
  rw [h.worker,host]

end EffectsAgree

theorem prepared (left : p.prepareRoots root = .ok (g,named)) (same : Revision p q reads)
    (within : Within (Instances.inventory g named) reads) : q.prepareRoots root = .ok (g,named) := by
  rw [Surface.RootSelection.cached_eq,←Surface.RootSelection.singleton_iff] at left ⊢
  exact same.specialized left within

theorem layout (initial : Placement.prepare p es trust x objects archive closed selection separate shareRows = .ok l)
    (rev : Revision p q l.workers.reads) (effects : EffectsAgree x y) :
    Placement.prepare q es trust y objects archive closed selection separate shareRows = .ok l := by
  have workers := (Layout.derived initial).prepared
  have next := rev.workers workers (by simp)
  rw [←initial]
  unfold Placement.prepare
  simp only [workers,next,effects]

/-- A successful plan supplies the read set. Replanning the same
    exports reproduces the full result, including ordering, generated
    names, payloads, opaque boundaries, bank decisions and receipts. -/
theorem under_edits (initial : plan p es trust x optimize objects archive dirs closed selection separate = .ok out)
    (revision : Revision p q out.reads) (effects : EffectsAgree x y) :
    plan q es trust y optimize objects archive dirs closed selection separate = .ok out := by
  obtain ⟨l,prepared,done⟩ := Result.bind_ok initial
  obtain ⟨_,_,use⟩ := Products.linked done
  rw [use.sources] at revision
  have next := layout prepared revision effects
  unfold plan
  simp only [RecipeOptions.inlineCalls] at next ⊢
  rw [next]
  change l.link es ⟨y,optimize,dirs,separate⟩ = _
  rw [←effects.link]
  exact done

theorem same_plan (initial : plan p es trust x optimize objects archive dirs closed selection separate = .ok out)
    (revision : Revision p q out.reads) : plan q es trust x optimize objects archive dirs closed selection separate = .ok out :=
  under_edits initial revision (fun _ => rfl)

theorem declaration (ran : plan p es trust x optimize objects archive dirs closed selection separate = .ok out)
    (used : n ∈ out.reads) : ∃ body, p.findProc? n = some body := by
  obtain ⟨_,_,_,cert⟩ := Plans.planned ran
  obtain ⟨_,_,basis⟩ := cert.layout.sources
  obtain ⟨i,need,rfl⟩ := (Plans.reads ran).mp used
  obtain ⟨body,found,_⟩ := (basis.inventory.resolved.resolved _ ((basis.inventory.needed _).mpr need)).1
  exact ⟨body,found⟩

/-- Exact minimum declaration set for a native request. A restricted
    program succeeds precisely when it retains every name in the read
    list. Every such restriction produces the identical complete plan. -/
theorem retain_iff (initial : plan p es trust x optimize objects archive dirs closed selection separate = .ok out) :
    plan (retain p keys) es trust x optimize objects archive dirs closed selection separate = .ok value ↔
      out.reads ⊆ keys ∧ value = out := by
  constructor
  · intro got
    have sub : value.reads ⊆ keys := by
      intro n m
      obtain ⟨_,hit⟩ := declaration got m
      exact present hit
    have full := same_plan got (restriction p sub).symm
    cases Except.ok.inj (full.symm.trans initial)
    exact ⟨sub,rfl⟩
  · rintro ⟨keep,rfl⟩
    exact same_plan initial (restriction p keep)

/-- At the package driver boundary, the linker establishes distinct
    names. Only the first lookup at names in the previous read list
    needs to agree between the two successfully linked input images. -/
theorem compile {r : LinkRequest} (initial : r.compile before = .ok out)
    (left : Vive.Compiler.Package.link before = .ok p) (right : Vive.Compiler.Package.link after = .ok q)
    (metadata : context p = context q)
    (members : ∀ n ∈ out.reads, p.findProc? n = q.findProc? n)
    (effects : EffectsAgree (r.options before).summaries (r.options after).summaries) :
    r.compile after = .ok out := by
  have revision := Revision.of_lookup (link_unique left) (link_unique right) metadata members
  unfold LinkRequest.compile at initial ⊢
  rw [left] at initial
  rw [right]
  exact under_edits initial revision effects

/-- Image-level reuse. Given a successful new merge, agreement on the
    retained implementations at the previous read set, common metadata
    and imported summaries suffices for the whole link. -/
theorem images {r : LinkRequest} (initial : r.compile before = .ok out)
    (left : coalesce before = .ok a) (right : coalesce after = .ok b)
    (inputs : Archives.Agreement a b out.reads) (effects : EffectsAgree (r.options before).summaries (r.options after).summaries) :
    r.compile after = .ok out := by
  obtain ⟨p,old,plan⟩ := Result.bind_ok initial
  obtain ⟨q,updated,revision⟩ := Archives.relink old left right inputs
  unfold LinkRequest.compile
  rw [updated]
  exact under_edits plan revision effects

end ViveProofs.Packages.Replay
