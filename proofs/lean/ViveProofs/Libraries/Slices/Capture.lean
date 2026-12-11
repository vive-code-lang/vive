-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend
import ViveProofs.Libraries.Slices.Basic
import ViveProofs.Libraries.Slices.Match
import ViveProofs.Libraries.Slices.Bounds.Query

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

inductive Routine where
  | basic (op : Basic)
  | matching (op : Match)
  | bound (side : Bounds.Side)
  | binary
  deriving DecidableEq

namespace Routine

def name : Routine → String
  | .basic op => op.name
  | .matching op => op.name
  | .bound .lower => "slice_lower_bound"
  | .bound .upper => "slice_upper_bound"
  | .binary => "slice_binary_search"

def all := Basic.all.map basic ++ Match.all.map matching ++ [.bound .lower,.bound .upper,.binary]

def named (name : String) := all.find? (·.name == name)

theorem named_eq (op : Routine) : named op.name = some op := by
  cases op with
  | basic b => cases b <;> decide
  | bound side => cases side <;> decide
  | binary => decide
  | matching k =>
    cases k with
    | check side | strip side => cases side <;> decide
    | _ => decide

def signature (op : Routine) (ty : Ty) :=
  match op with
  | .basic b => b.signature ty
  | .matching k => k.signature ty
  | .bound _ => [.slice ty,.ref ty,.word]
  | .binary => [.slice ty,.ref ty,.word,.word]

def Implementation (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Routine → Type
  | .basic b => PLift (Body q b.code b.locals)
  | .matching k => k.Implementation rs p q ty
  | .bound s => Bounds.Named s rs p q ty
  | .binary => Binary.Worker rs p q ty

private def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) :
    (op : Routine) → Option (Implementation rs p q ty op)
  | .basic b => body? q b.code b.locals
  | .matching k => k.inspect rs p q ty
  | .bound side => Bounds.named? side rs p q ty
  | .binary => Binary.inspect rs p q ty

structure Worker (rs : List Record) (p : Checked) (q : CheckedProc) (op : Routine) where
  ty : Ty
  params : q.decl.args.map (·.ty) = op.signature ty
  implementation : op.Implementation rs p q ty

private def element : Ty → Option Ty
  | .slice ty | .ref (.buf ty) => some ty
  | _ => none

def read (op : Routine) (rs : List Record) (p : Checked) (q : CheckedProc) : Option (Worker rs p q op) := do
  let input ← q.decl.args.head?
  let ty ← element input.ty
  if h : q.decl.args.map (·.ty) = op.signature ty then
    let w ← op.inspect rs p q ty
    return ⟨ty,h,w⟩
  else none

end Routine

def Verified (rs : List Record) (p : Checked) (q : CheckedProc) :=
  ∀ op : Routine, q.decl.sourceName = op.name → Nonempty (op.Worker rs p q)

private def recognize (rs : List Record) (p : Checked) (q : CheckedProc) : Except String (PLift (Verified rs p q)) :=
  match found : Routine.named q.decl.sourceName with
  | none => .ok ⟨fun op h => by rw [h,op.named_eq] at found; contradiction⟩
  | some op => do
    let some worker := op.read rs p q | throw s!"{q.decl.name}: unsupported {op.name} worker"
    return ⟨fun candidate h => by
      rw [h,candidate.named_eq] at found
      cases Option.some.inj found
      exact ⟨worker⟩⟩

private def each (rs : List Record) (p : Checked) : (qs : List CheckedProc) →
    Except String (PLift (∀ q ∈ qs, Verified rs p q))
  | [] => .ok ⟨by simp⟩
  | q::qs => do
    let h ← recognize rs p q
    let t ← each rs p qs
    return ⟨by
      intro impl hit
      rcases List.mem_cons.mp hit with rfl | more
      · exact h.down
      · exact t.down _ more⟩

def check (rs : List Record) (p : Checked) := each rs p p.procs

structure Certificate (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  workers : ∀ q ∈ source.selected.graph.procs, Verified source.input.records source.selected.graph q

def Certificate.inventory (g : Certificate files root) :=
  g.source.selected.graph.procs.filter fun q => (Routine.named q.decl.sourceName).isSome

def certify (files : Vive.Source.Files) (root : String) : Except String (Certificate files root) := do
  let source ← Surface.certify files root
  let h ← check source.input.records source.selected.graph
  return ⟨source,h.down⟩

end ViveProofs.Libraries.Slices
