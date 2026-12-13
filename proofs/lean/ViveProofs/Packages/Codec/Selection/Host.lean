-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Roots
import ViveProofs.Packages.Replay.Concrete
import ViveProofs.Packages.Codec.Provider
import Vive.Compiler.Package.Reference
import Vive.Compiler.HostCall.Command

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

open Reference
open Vive.Compiler.Package (invokeReference referenceProgram bindByteData BytePayloads)
open Vive.Compiler (HostCall)
open Vive.Compiler.HostCall (runEntry)

theorem entry (p : Checked) (n : String) : (graph p).entry n = (p.entry n).map worker := by
  unfold Checked.entry; rw [declarations]; cases p.findProc? n <;> rfl

theorem host (tokens : Headers p) (n : String) (objects : Bool) :
    prepareHostEntry (graph p) n objects = prepareHostEntry p n objects := by
  simp only [prepareHostEntry,lower tokens]

theorem observed (tokens : Headers p) (n : String) :
    runHostObserved (graph p) n inputs fuel policy = runHostObserved p n inputs fuel policy := by
  simp only [runHostObserved,host tokens]

theorem words (tokens : Headers p) (n : String) :
    runWordsObserved (graph p) n inputs fuel policy = runWordsObserved p n inputs fuel policy := by
  simp only [runWordsObserved,Execution.lookup,then_map,observed tokens]
  rfl

theorem abi (p : Checked) (root : String) (inputs : List String) :
    HostCall.prepare (graph p) root inputs names = HostCall.prepare p root inputs names := by
  simp only [HostCall.prepare,HostCall.prepareWith,entry,then_map]
  rfl

theorem run_entry (tokens : Headers p) (flags : List String) (resolve : String → Result String) :
    runEntry (graph p) flags resolve names = runEntry p flags resolve names := by
  simp only [runEntry,HostCall.prepareTyped,host tokens]

private theorem first_missing (u : Image) :
    ((image u).members.find? (·.body.isNone)) = (u.members.find? (·.body.isNone)).map member := by
  simp [image,List.find?_map,Function.comp_def,member]

/-- Archive transport changes instruction token spellings. Byte payloads
    resolve in the same local slots on either side of that transport. -/
private theorem bind_worker (bytes : BytePayloads) (q : CheckedProc) :
    bindByteData.bindProc bytes (worker q) = (bindByteData.bindProc bytes q).map worker := by
  have uses : bindByteData.usesBytes (worker q) = bindByteData.usesBytes q := rfl
  have same : (worker q).decl.locals = q.decl.locals := rfl
  simp only [bindByteData.bindProc,uses,same,pure_bind]
  split
  · cases q.decl.locals.mapM (bindByteData.bindSlot bytes) <;> rfl
  · rfl

private theorem bind_workers (bytes : BytePayloads) (qs : List CheckedProc) :
    (qs.map worker).mapM (bindByteData.bindProc bytes) =
      (qs.mapM (bindByteData.bindProc bytes)).map (List.map worker) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,ih,bind_worker]
    cases bindByteData.bindProc bytes q <;> cases qs.mapM (bindByteData.bindProc bytes) <;> rfl

private theorem bound (p : Checked) (bytes : BytePayloads) :
    bindByteData (graph p) bytes = (bindByteData p bytes).map graph := by
  have same : (graph p).procs.any bindByteData.usesBytes = p.procs.any bindByteData.usesBytes := by
    simp only [graph,List.any_map]; rfl
  simp only [bindByteData,same,pure_bind]
  split
  · rw [show (graph p).procs = p.procs.map worker from rfl,bind_workers]
    cases p.procs.mapM (bindByteData.bindProc bytes) with
    | error => rfl
    | ok qs =>
      exact congrArg Except.ok (relocated {p with procs := qs})
  · rfl

/-- Header obligations for a selected worker are independent of its locals. -/
private def withoutLocals (q : CheckedProc) : Proc := {q.decl with locals := []}

private theorem bound_rows (qs : List CheckedProc)
    (ok : qs.mapM (bindByteData.bindProc bytes) = .ok rs) :
    rs.map withoutLocals = qs.map withoutLocals := by
  induction qs generalizing rs with
  | nil => cases ok; rfl
  | cons q qs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨r,row,rest⟩ := Result.bind_ok ok
    obtain ⟨rest,more,h⟩ := Result.bind_ok rest
    cases h
    have same : withoutLocals r = withoutLocals q := by
      simp only [bindByteData.bindProc,pure_bind] at row
      split at row
      · obtain ⟨_,_,e⟩ := Result.bind_ok row
        cases e; rfl
      · cases row; rfl
    simp only [List.map_cons,same,ih more]

theorem bound_headers (ready : Headers p) (ok : bindByteData p bytes = .ok u) :
    Headers u := by
  simp only [bindByteData,pure_bind] at ok
  split at ok
  · obtain ⟨qs,rows,h⟩ := Result.bind_ok ok
    cases h
    let u := ByteLiterals.intern {p with procs := qs}
    have same : u.procs.map withoutLocals = p.procs.map withoutLocals := by
      simp only [u,Compiler.ByteLiterals.intern_eq,List.map_map]
      exact bound_rows p.procs rows
    intro n q hit
    have eq := congrArg (List.find? (fun d : Proc => d.name == n)) same
    rw [List.find?_map,List.find?_map] at eq
    change (u.procs.find? (fun q => q.decl.name == n)).map withoutLocals =
      (p.procs.find? (fun q => q.decl.name == n)).map withoutLocals at eq
    rw [← Checked.findProc?_eq,← Checked.findProc?_eq,Instances.procedure_iff.mp hit] at eq
    cases found : p.findProc? n with
    | none => rw [found] at eq; contradiction
    | some orig =>
      rw [found] at eq
      change HeaderForm (withoutLocals q)
      rw [Option.some.inj eq]
      exact ready n orig (Instances.procedure_iff.mpr found)
  · cases ok; exact ready

theorem reference (us : List Image) :
    referenceProgram (us.map image) bytes selectors = (referenceProgram us bytes selectors).map graph := by
  have other := coalesce_image us
  cases h : Vive.Compiler.Package.coalesce us with
  | error e =>
    rw [h] at other
    simp only [referenceProgram,h,other]
    rfl
  | ok u =>
    rw [h] at other
    change Vive.Compiler.Package.coalesce (us.map image) = .ok (image u) at other
    have same := link_image us
    simp only [Vive.Compiler.Package.link,h,other,bind,Except.bind] at same
    simp only [referenceProgram,h,other,bind,Except.bind,first_missing,same]
    cases u.members.find? (·.body.isNone) with
    | some => rfl
    | none =>
      cases u.link with
      | error => rfl
      | ok p => exact bound p bytes

theorem invoke (ready : ∀ p, referenceProgram us bytes selectors = .ok p → Headers p) (root : String) :
    (reopen us >>= fun units => invokeReference units root inputs fuel bytes names selectors) =
      invokeReference us root inputs fuel bytes names selectors := by
  rw [reopen_image]
  change invokeReference (us.map image) root inputs fuel bytes names selectors = invokeReference us root inputs fuel bytes names selectors
  unfold invokeReference
  rw [reference,then_map]
  apply Replay.bind_same
  intro p h
  simp only [HostCall.prepareTyped,host (ready p h)]

end ViveProofs.Packages.Codec.Select
