-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Package
import ViveProofs.Cost.Cache.Reads
import ViveProofs.Cost.Cache.Policy

/-! A local implementation edit can replace the package context. Compare
    the inputs of each body actually selected from the previous cache.
    Missing and invalidated entries use the edited source directly. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (Previous)

def external (b : Body) := b.decl.nativeLeaf.isSome || b.decl.isMethod

/-- Inputs to the worklist and its captured masks. Call targets may
    differ in their implementation while agreeing on their frames. -/
structure Frame (a b : Bodies) (x y : Body) : Prop where
  input : x.input = y.input
  code : x.code = y.code
  records : a.program.records = b.program.records
  calls : ∀ ins ∈ x.code, Reads.LookupEq a.program b.program (Reads.target ins)
  choices : Policy.choices x.input x.code a.withoutErr (a.plan x) = Policy.choices y.input y.code b.withoutErr (b.plan y)

def Preserves (a b : Bodies) (x y : Body) :=
  external x ∧ external y ∨ ¬external x ∧ ¬external y ∧ Frame a b x y

private def data (r : Check.Flow.Report) : Payload := ⟨r.1.rows,r.2.1.map Occupancy.mask,r.2.2⟩

private theorem captured (a : Bodies) (x : Body) :
    (a.admit x (a.plan x)).map payload = if external x then .ok ⟨#[],#[],[]⟩ else
      (Check.flow a.program x.input x.code a.withoutErr (a.plan x)).map data := by
  unfold external Bodies.admit
  split
  · rfl
  · simp only [pure_bind]
    cases Check.flow a.program x.input x.code a.withoutErr (a.plan x) with
    | error _ => rfl
    | ok r => rcases r with ⟨_,_,_⟩; rfl

def Unique (c : Bodies) := (c.program.procs.map Proc.name).Nodup

theorem Job.unique (ok : Request.prepare r = .ok j) : Unique j.batch := bound_unique (binding ok [] plain)

theorem Preserves.equivalent (h : Preserves a b x y) (old : Unique a) (new : Unique b) :
    (a.admit x (a.plan x)).map payload = (b.admit y (b.plan y)).map payload := by
  rw [captured,captured]
  rcases h with ⟨header,header'⟩ | ⟨worker,worker',frame⟩
  · rw [if_pos header,if_pos header']
  rw [if_neg worker,if_neg worker']
  have compatible : Reads.Compatible a.program b.program x.code := ⟨frame.records,old,new,frame.calls⟩
  have same := frame.choices
  rw [frame.code,frame.input] at same
  rw [Reads.flow_eq compatible,frame.code,frame.input,Policy.flow same]

theorem Preserves.transfer (h : Preserves a b x y) (old : Unique a) (new : Unique b)
    (record : Recorded a x saved) : Recorded b y saved := by
  obtain ⟨q,ok,stored⟩ := record
  have eq := h.equivalent old new
  rw [ok] at eq
  cases done : b.admit y (b.plan y) with
  | error _ => rw [done] at eq; contradiction
  | ok current => rw [done] at eq; exact ⟨_,done,stored.trans (Except.ok.inj eq)⟩

def Earlier (j : Job) (name : String) (b : Body) :=
  ∃ d ∈ j.bound.locals, d.name = name ∧ Diagnostics.Cache.body j.bound j.env d = .ok b

def Hits (prior current : Job) (prev : Archive) :=
  ∀ local_ y, (local_,.ok y) ∈ current.bound.locals.zip current.batch.resolved →
    selected (current.saved prev) current.batch y →
    ∀ x, Earlier prior y.decl.name x → Preserves prior.batch current.batch x y

theorem History.update (h : History source_ prev) (before : source_.prepare = .ok prior)
    (after : Request.prepare r = .ok curr) (retained_ : Hits prior curr prev) : Eligible r prev := by
  intro job ok
  cases Except.ok.inj (ok.symm.trans after)
  intro pair mem next checked_ yes old idx
  obtain ⟨d,here,worker,source_,name,saved⟩ := h.complete before _ (picked prev idx)
  have match_ : (pair.1,.ok next) ∈ curr.bound.locals.zip curr.batch.resolved := by rw [←checked_]; exact mem
  have was : Earlier prior next.decl.name worker := ⟨d,here,name.symm,source_⟩
  exact (retained_ _ _ match_ yes _ was).transfer (Job.unique before) (Job.unique after) saved

/-- Semantic package result after arbitrary edits to invalidated
    workers and edits preserving the checker inputs of selected hits. -/
theorem local_edit (h : History source_ prev) (before : source_.prepare = .ok prior)
    (after : Request.prepare r = .ok curr) (retained_ : Hits prior curr prev) (f : Refine) :
    (r.produce prev f).map result = (r.produce [] f).map result :=
  replay (h.update before after retained_) f

/-- Successful replacement re-establishes complete cache provenance
    for the edited request, including freshly checked workers. -/
theorem History.replaced (h : History source_ prev) (before : source_.prepare = .ok prior)
    (after : Request.prepare r = .ok curr) (retained_ : Hits prior curr prev) (keeps : Keeps f)
    (success : r.produce prev f = .ok updated) : History r updated.cache :=
  .certified (h.update before after retained_) keeps success

end ViveProofs.Cost.Cache
