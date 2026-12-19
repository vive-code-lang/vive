-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Reload
import ViveProofs.Packages.Codec.Coalesce
import ViveProofs.Packages.Loaded

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson)
open Vive.Core
open scoped Vive.Compiler.Package.WordCodec

open Vive.Compiler.Package (Member Body SavedFrame)
open Compiler.ByteLiterals

def worker (q : CheckedProc) : CheckedProc := {q with decl := procedure q.decl}
def graph (p : Checked) : Checked := {p with procs := p.procs.map worker}

private theorem key_at (p : Proc) (pc : Nat) : (procedure p).body[pc]?.any (·.keySnapshot) = p.body[pc]?.any (·.keySnapshot) := by
  simp only [procedure,Array.getElem?_map]; cases p.body[pc]? <;> rfl

theorem build_same (d : Proc) (code : Array Instr) (calls : SSA.Signatures) (retained : String → List Nat) :
    SSA.build (procedure d) code calls retained = SSA.build d code calls retained :=
  SSA.build_metadata _ _ (key_at d) (by
    funext pc
    simp only [SSA.Builder.deferredResult,procedure,Array.getElem?_map]
    cases d.body[pc]? <;> rfl) _ _ _

theorem open_body (b : Body) (calls : SSA.Signatures) : (body b).open calls = worker (b.open calls) := by
  simp only [body,Body.open,SavedFrame.open,worker,CheckedProc.ofCode,CheckedProc.ofFrame,build_same]

theorem open_member (m : Member) (sigs : SSA.Signatures) : Loaded.opened sigs (member m) = worker (Loaded.opened sigs m) := by
  unfold Loaded.opened
  cases h : m.body
  · simp only [member,h,Option.map,Option.elim]
    let d := (Loaded.opaqueWorker m sigs).decl
    change CheckedProc.ofCode (procedure d) #[] #[] #[] sigs = worker (CheckedProc.ofCode d #[] #[] #[] sigs)
    simp only [worker,CheckedProc.ofCode,CheckedProc.ofFrame,build_same]
  · simp [member,h,open_body]

theorem signatures (m : Image) : Loaded.signatures (image m) = Loaded.signatures m := by
  unfold Loaded.signatures image SSA.signatures
  simp only [List.foldl_map,List.isEmpty_iff_length_eq_zero,List.length_map]
  rfl

theorem materialized (m : Image) (ms : MethodTable) : Loaded.image (image m) ms = graph (Loaded.image m ms) := by
  unfold Loaded.image
  rw [signatures]
  simp only [graph,image,List.map_map,Function.comp_def,open_member]

theorem pool (p : Checked) : finalPool (graph p) = finalPool p := by
  unfold finalPool contents graph
  simp only [List.flatMap_map]
  rfl

theorem relocated (p : Checked) : ByteLiterals.intern (graph p) = graph (ByteLiterals.intern p) := by
  rw [intern_eq,intern_eq,pool]
  simp only [graph,List.map_map]
  rfl

theorem declarations (p : Checked) (name : String) : (graph p).findProc? name = (p.findProc? name).map worker := by
  rw [Checked.findProc?_eq,Checked.findProc?_eq]
  simp only [graph,List.find?_map]
  rfl

open Vive.Compiler.Package (link coalesce mergeMethods)

theorem reopen_image (us : List Image) : reopen us = .ok (us.map image) := by
  unfold reopen
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.mapM_cons,show recover u = .ok (image u) from read_image u,ih]
    rfl

/-- Every link failure, including a conflicting diamond or a malformed
    member, survives transport. On success only the source token
    representation in procedure declarations changes. -/
theorem link_image (us : List Image) : link (us.map image) = (link us).map graph := by
  have other := coalesce_image us
  cases h : coalesce us with
  | error e =>
    rw [h] at other
    simp only [link,h,other]
    rfl
  | ok u =>
    rw [h] at other
    change coalesce (us.map image) = .ok (image u) at other
    rw [Loaded.project other,Loaded.project h]
    have same : mergeMethods [image u] = mergeMethods [u] := table [u]
    rw [same,show (image u).records = u.records from rfl]
    cases Loaded.validate u.records <;> try rfl
    simp only [bind,Except.bind]
    cases mergeMethods [u] with
    | error => rfl
    | ok ms => simp only [Except.map,materialized,relocated]

theorem reopened_link (us : List Image) : (reopen us >>= link) = (link us).map graph := by
  rw [reopen_image]; exact link_image us

theorem linked (ok : reopen us = .ok vs) (orig : link us = .ok a) (copy : link vs = .ok b) :
    b.records = a.records ∧ b.methods = a.methods ∧ b.residentEdits = a.residentEdits := by
  have out := reopened_link us
  rw [ok,orig] at out
  have hit : link vs = .ok (graph a) := out
  cases Except.ok.inj (copy.symm.trans hit)
  exact ⟨rfl,rfl,rfl⟩

end ViveProofs.Packages.Codec
