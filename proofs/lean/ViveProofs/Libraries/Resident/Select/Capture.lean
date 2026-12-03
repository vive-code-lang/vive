-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Select.Natural

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Select

structure NaturalWorker (rs : List Record) (p : Checked) (q : CheckedProc) where
  ty : Ty
  params : q.decl.args.map (·.ty) = [.buf ty,.word,.word,.word]
  implementation : Default rs p q ty

structure PolicyWorker (p : Checked) (q : CheckedProc) where
  ty : Ty
  policy : Ty
  params : q.decl.args.map (·.ty) = [.buf ty,.word,.word,.ref policy,.word]
  implementation : Layout p q

abbrev naturalName := "slice_select_nth_unstable"
abbrev policyName := "slice_select_nth_unstable_by"

def natural? (rs : List Record) (p : Checked) (q : CheckedProc) : Option (NaturalWorker rs p q) :=
  match h : (q.decl.args.map (·.ty) : List Ty) with
  | [.buf ty,.word,.word,.word] => do
    let impl ← read rs p q ty
    return ⟨ty,h,impl⟩
  | _ => none

def policy? (p : Checked) (q : CheckedProc) : Option (PolicyWorker p q) :=
  match h : (q.decl.args.map (·.ty) : List Ty) with
  | [.buf ty,.word,.word,.ref policy,.word] => do
    let impl ← inspect p q
    return ⟨ty,policy,h,impl⟩
  | _ => none

def applies (q : CheckedProc) := q.decl.sourceName == naturalName || q.decl.sourceName == policyName

/-- The applicable set consists of every retained specialization of
    either source worker, even when a caller selects several policies. -/
structure Verified (rs : List Record) (p : Checked) (q : CheckedProc) : Prop where
  natural : q.decl.sourceName = naturalName → Nonempty (NaturalWorker rs p q)
  byOrder : q.decl.sourceName = policyName → Nonempty (PolicyWorker p q)

private def one (rs : List Record) (p : Checked) (q : CheckedProc) : Except String (PLift (Verified rs p q)) := do
  if name : q.decl.sourceName = naturalName then
    let some worker := natural? rs p q | throw s!"{q.decl.name}: expected natural rank selection"
    return ⟨⟨fun _ => ⟨worker⟩,fun h => by rw [name] at h; contradiction⟩⟩
  else if custom : q.decl.sourceName = policyName then
    let some worker := policy? p q | throw s!"{q.decl.name}: expected rank selection by a comparator"
    return ⟨⟨fun h => (name h).elim,fun _ => ⟨worker⟩⟩⟩
  else
    return ⟨⟨fun h => (name h).elim,fun h => (custom h).elim⟩⟩

private def each (rs : List Record) (p : Checked) : (qs : List CheckedProc) →
    Except String (PLift (∀ q ∈ qs, Verified rs p q))
  | [] => .ok ⟨by simp⟩
  | q::qs => do
    let head ← one rs p q
    let tail ← each rs p qs
    return ⟨by
      intro worker h
      rcases List.mem_cons.mp h with rfl|rest
      · exact head.down
      · exact tail.down _ rest⟩

structure Certificate (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  verified : ∀ q ∈ source.selected.graph.procs, Verified source.input.records source.selected.graph q

def Certificate.workers (g : Certificate files root) := g.source.selected.graph.procs.filter applies

def check (rs : List Record) (p : Checked) := each rs p p.procs

def certify (files : Vive.Source.Files) (root : String) : Except String (Certificate files root) := do
  let src ← Surface.certify files root
  let h ← check src.input.records src.selected.graph
  return ⟨src,h.down⟩

end Select

end ViveProofs.Libraries.Resident
