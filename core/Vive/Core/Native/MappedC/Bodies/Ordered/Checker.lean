-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Ordered.Pairs
import Vive.Core.Native.MappedC.Bodies.Group

/-! Validate all reached labels, including the fast body, cold
fallback, induction updates and exits. The first incoming edge
proposes a row for the label. Every edge supplies that row. -/
namespace Vive.Core.Native.MappedC.Bodies.Ordered
open Vive.C.Mapped.Body (Block Vars Function)
abbrev Table := List (String × Mode)

private def carry (edge : String × Mode) : String × Mode :=
  (edge.1,if (edge.1.splitOn "_ordered_").length > 1 then edge.2 else none)

private partial def collect (w : Function) (pending seen : Table) : Table :=
  match pending with
  | [] => seen
  | (label,mode)::rest =>
    if (seen.lookup label).isSome then collect w rest seen else
      let more := (w.fetch label).elim [] (edges w.vars mode)
      collect w (more.map carry ++ rest) ((label,mode)::seen)

def proposal (w : Function) := collect w [(w.entry,none)] []

def Closed (t : Table) (out : Table) :=
  ∀ e ∈ out, (t.lookup e.1).any fun s => decide (inherits e.2 s)

instance : Decidable (Closed t out) := by unfold Closed; infer_instance

inductive Step (schema : Schema) (w : Context) (pc : Nat) (m : Mode) : Instr → Block → Prop
  | ret (has : results w.proc ok ⊆ w.row pc) : Step schema w pc m (.ret ok) (.ret ok)
  | run (baseline : Local schema w pc (w.row pc) i b)
      (paired : Paired w.worker.vars (w.row pc) m block b) : Step schema w pc m i block

private def step? (s : Schema) (w : Context) (pc : Nat) (m : Mode) :
    (i : Instr) → (b : Block) → Option (PLift (Step s w pc m i b))
  | .ret ok,b =>
    if h : results w.proc ok ⊆ w.row pc ∧ b = .ret ok then some ⟨h.2.symm ▸ .ret h.1⟩ else none
  | i,b => do
    let cold ← rename (← w.worker.fetch (C.label pc))
    let h ← local? s w pc (w.row pc) cold i
    let j ← pair w.worker.vars (w.row pc) m b cold
    return ⟨.run h.down j.down⟩

def Site (schema : Schema) (w : Context) (t : Table) (node : String × Mode) :=
  let pc := position node.1
  ∃ i b, w.proc.code[pc]? = some i ∧ w.worker.fetch node.1 = some b ∧
    Step schema w pc node.2 i b ∧ Closed t (edges w.worker.vars node.2 b)

def check (schema : Schema) (w : Context) (t : Table) (node : String × Mode) :
    Result (PLift (Site schema w t node)) :=
  let pc := position node.1
  match src : w.proc.code[pc]?, dst : w.worker.fetch node.1 with
  | some i,some b =>
    if ok : Closed t (edges w.worker.vars node.2 b) then
      match step? schema w pc node.2 i b with
      | some h => .ok ⟨_,_,src,dst,h.down,ok⟩
      | none => .error s!"{w.proc.decl.name}: unsupported versioned C transition at {node.1}"
    else .error s!"{w.proc.decl.name}: missing facts on a C edge from {node.1}"
  | _,_ => .error s!"{w.proc.decl.name}: missing instruction or versioned C label at {node.1}"

def Start (w : Context) (table : Table) :=
  position w.worker.entry = 0 ∧ (w.worker.entry,none) ∈ table ∧
  w.proc.decl.nativeLeaf.isNone ∧ w.next 0 (inputs w.proc) ∧
  (∀ pc ∈ w.labels, index (C.label pc) = pc)

instance : Decidable (Start w t) := by unfold Start; infer_instance

structure Certificate (u : Inventory) (key : Key) where
  root : Context
  selected : u.lookup key = some root
  table : Table
  start : Start root table
  sites : ∀ node ∈ table, Site u.schema root table node

def certify (u : Inventory) (key : Key) : Result (Certificate u key) :=
  match selected : u.lookup key with
  | none => .error s!"{key.1}: missing versioned worker '{key.2}'"
  | some w => do
    let t := proposal w.worker
    if h : Start w t then
      let proof ← ScalarC.Workers.each (check u.schema w t) t
      return ⟨w,selected,t,h,proof.down⟩
    else throw s!"{key.1}: unsupported versioned worker entry"

end Vive.Core.Native.MappedC.Bodies.Ordered
