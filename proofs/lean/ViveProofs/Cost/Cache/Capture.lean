-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.ProcedureNames
import Vive.Core.Check.Names
import ViveProofs.Cost.Cache.Rows

/-! Recover a saved frame's source from an accepted batch. A subset
    of genuine rows can be installed in any order. Distinct internal
    procedure names connect each retrieved row to its local body. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (Previous packageMemo)
open Diagnostics.Cache (body restored obtainProc)

abbrev Archive := List (String × Previous)

private theorem inserted (xs : Archive) (m : Saved) (hit : (m.insertMany xs)[name]? = some previous) :
    m[name]? = some previous ∨ (name,previous) ∈ xs := by
  induction xs generalizing m with
  | nil => exact .inl (by simpa using hit)
  | cons x xs ih =>
    rcases x with ⟨n,v⟩
    rw [Std.HashMap.insertMany_cons] at hit
    rcases ih _ hit with ready|later
    · rw [Std.HashMap.getElem?_insert] at ready
      split at ready
      · rename_i same
        simp_all
      · exact .inl ready
    exact .inr (List.mem_cons_of_mem _ later)

theorem picked (xs : Archive) (hit : (Std.HashMap.ofList xs)[name]? = some previous) :
    (name,previous) ∈ xs := by
  have eq : Std.HashMap.ofList xs = (∅ : Saved).insertMany xs := by
    cases xs with
    | nil => simp
    | cons x xs => rcases x with ⟨k,v⟩; rw [Std.HashMap.ofList_cons,Std.HashMap.insertMany_cons]
  rw [eq] at hit
  exact (inserted xs _ hit).resolve_left (by simp)

def Keeps (f : Refine) := ∀ q quiet output, f q quiet = .ok output →
  output.decl.name = q.decl.name ∧ payload output = payload q

theorem plain_keeps : Keeps plain := by
  intro q _ _ eq
  cases Except.ok.inj eq
  exact ⟨rfl,rfl⟩

private theorem acquired (source_ : Genuine c saved (.ok b))
    (done : obtainProc c (packageMemo identity saved f) b = .ok q) :
    ∃ fresh, c.admit b (c.plan b) = .ok fresh ∧ q.decl = fresh.decl ∧ payload q = payload fresh := by
  rcases (Diagnostics.Cache.obtain_eq ..).mp done with hit|⟨_,fresh⟩
  · obtain ⟨fresh,valid,rfl⟩ := authentic source_ (identity := identity) (f := f) hit
    exact ⟨_,valid,rfl,saved_payload _⟩
  exact ⟨_,fresh,rfl,rfl⟩

private theorem captured (source_ : Genuine c saved read_) (keeps : Keeps f)
    (done : c.cached (packageMemo identity saved f) sig read_ = .ok r) :
    ∃ b q, read_ = .ok b ∧ c.admit b (c.plan b) = .ok q ∧
      r.member.checked.decl.name = b.decl.name ∧ payload r.member.checked = payload q := by
  cases read_ with
  | error msg => contradiction
  | ok b =>
    rw [issued] at done
    cases hit : refined c saved f b with
    | error msg => rw [hit] at done; contradiction
    | ok last =>
      rw [hit] at done
      cases Except.ok.inj done
      obtain ⟨first,got,ran⟩ := Result.bind_ok hit
      obtain ⟨fresh,valid,same,data⟩ := acquired source_ (identity := "") (f := f) got
      obtain ⟨name_,payload_⟩ := keeps _ _ _ ran
      have decl := same.trans (source valid).decl
      exact ⟨b,fresh,rfl,valid,name_.trans (congrArg Proc.name decl),payload_.trans data⟩

private theorem named (h : body bound env d = .ok b) : b.decl.name = d.name := by
  unfold body at h
  cases e : resolveBody bound.source bound.calls bound.methods d
  · rw [e] at h; contradiction
  next raw =>
    rw [e] at h
    cases Except.ok.inj h
    let batch := bound.batch env
    have same : contract (raw.elaborate batch.callees batch.withoutErr).decl = declaredContract bound.source.records d :=
      raw.elaborate_contract.trans (resolveBody_contract e)
    have name := congrArg Proc.name same
    unfold declaredContract at name
    split at name <;> exact name

private theorem entries (b : BoundBodies) (env : Imports) :
    b.locals.zip (b.batch env).resolved = b.locals.map (fun d => (d,body b env d)) := by
  have exists_ : (b.batch env).resolved = b.locals.map (body b env) := by
    simp only [BoundBodies.batch,prepareBodies,List.map_map]
    rfl
  rw [exists_]
  generalize body b env = f
  generalize b.locals = xs
  induction xs <;> simp_all

def Stored (b : BoundBodies) (env : Imports) (name : String) (old : Previous) :=
  ∃ sig ∈ b.locals, ∃ item, body b env sig = .ok item ∧ name = sig.name ∧ Recorded (b.batch env) item old

def Complete (b : BoundBodies) (env : Imports) (saved : Archive) :=
  ∀ pair ∈ saved, Stored b env pair.1 pair.2

theorem Complete.subset (valid : Complete b env entries_) (sub : ∀ pair ∈ rows_, pair ∈ entries_) :
    Complete b env rows_ := fun x mem => valid x (sub x mem)

theorem distinct (h : bindBodies p concrete env memo = .ok b) : (b.locals.map Proc.name).Nodup := by
  have unique := bound_unique h
  rw [(bound_records h).2.1,List.map_append] at unique
  exact (List.pairwise_append.mp unique).1

theorem Complete.authentic (all : Complete b env saved) (unique : (b.locals.map Proc.name).Nodup) :
    Authentic (b.batch env) b.locals (.ofList saved) := by
  intro pair mem worker run _ old idx
  rw [entries] at mem
  obtain ⟨d,found,rfl⟩ := List.mem_map.mp mem
  change body b env d = .ok worker at run
  have present := all _ (picked saved idx)
  obtain ⟨decl,eligible,prior,ok,eq,payload_⟩ := present
  have name : d.name = decl.name := (named run).symm.trans eq
  have current := findDecl?_named unique found
  rw [name,findDecl?_named unique eligible] at current
  cases Option.some.inj current
  cases Except.ok.inj (ok.symm.trans run)
  exact payload_

def Written (rows_ : List Row) (archive : Archive) := ∀ pair ∈ archive,
  ∃ r ∈ rows_, pair.1 = r.member.checked.decl.name ∧ retained pair.2 = payload r.member.checked

theorem complete (auth : Authentic (b.batch env) b.locals saved) (keeps : Keeps f)
    (done : rows (b.batch env) b.locals (packageMemo identity saved f) = .ok output)
    (emitted : Written output archive) : Complete b env archive := by
  intro pair mem
  obtain ⟨r,hr,name,match_⟩ := emitted pair mem
  obtain ⟨x,hx,checked_⟩ := Result.mapM_produced done hr
  have valid := auth x hx
  rw [entries] at hx
  obtain ⟨d,found,rfl⟩ := List.mem_map.mp hx
  obtain ⟨item,q,read_,fresh,same,data⟩ := captured valid keeps checked_
  exact ⟨d,found,item,read_,name.trans (same.trans (named read_)),q,fresh,match_.trans data⟩

end ViveProofs.Cost.Cache
