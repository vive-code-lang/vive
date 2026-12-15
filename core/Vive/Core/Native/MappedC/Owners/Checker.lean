-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.MappedC.Owners.Rules
import Vive.Core.Native.MappedC.Bodies.Entry

/-! Check the source and emitted C along each edge of the private
owner worker. Every nested read is supplied by the allocation
mode or by a preceding store. -/
namespace Vive.Core.Native.MappedC.Owners

open Bodies (Context Inventory Key Form inputs)
open Analysis.Premises (matches?)
open Vive.C.Mapped.Body (Block)

private def read? (t : Table) (pc dst src : Nat) (i : UInt64) (y : Nat) (b : Block) :
    Option (PLift (Read t pc dst src i y b)) :=
  match b with
  | .owner (.load _ _ _ _ no) => matches? _ (Read.direct (no := no))
  | .assign _ (.value x) _ => matches? _ (Read.cached (x := x))
  | _ => none

private def rejection : Block → Option String
  | .owner (.store _ _ _ _ f) => f
  | _ => none

private def special (schema : Schema) (w : Context) (t : Table) (pc : Nat) (b : Block) :
    (i : Instr) → Option (PLift (Rule schema w t pc i b))
  | .ret _ => matches? b Rule.done
  | .step (.alloc _ (.lit _)) .. => matches? b (Rule.allocate (allocMode := allocationMode b))
  | .step (.fromWords ..) .. => matches? b Rule.fromWords
  | .step (.store d (.lit _) _) .. => do
    let p ← (plans t pc).live.lookup d
    matches? b (Rule.store (p := p) (no := rejection b))
  | .step (.load dst d (.lit i)) y _ => do
    let p ← (plans t pc).live.lookup d
    if ok : loads w t pc p dst d i y then
      let read ← read? t pc dst d i y b
      return ⟨.load ok read.down⟩
    else none
  | .step (.load _ d _) .. => do
    let p ← (plans t pc).live.lookup d
    matches? b (Rule.checked (p := p))
  | .step (.move src _) .. => do
    let p ← (plans t pc).live.lookup src
    matches? b (Rule.move (p := p))
  | .step (.drop d) .. => do
    let p ← (plans t pc).live.lookup d
    matches? b (Rule.drop (p := p))
  | _ => none

def PairAt (schema : Schema) (w : Context) (t : Table) (pc : Nat) :=
  ∃ i b, w.proc.code[pc]? = some i ∧ w.worker.fetch (C.label pc) = some b ∧ Rule schema w t pc i b

def pair (schema : Schema) (w : Context) (t : Table) (pc : Nat) : Result (PLift (PairAt schema w t pc)) :=
  match src : w.proc.code[pc]?, dst : w.worker.fetch (C.label pc) with
  | some i,some b => do
    if let some h := special schema w t pc b i then return ⟨i,b,src,dst,h.down⟩
    if side : passage t pc i then
      if let some h := Bodies.local? schema w pc (w.row pc) b i then return ⟨i,b,src,dst,.ordinary h.down side⟩
    throw s!"{w.proc.decl.name}: unsupported C owner transition at PC {pc}"
  | _,_ => .error s!"{w.proc.decl.name}: missing owner instruction or C label at PC {pc}"

def Initial (w : Context) (t : Table) :=
  clear t 0 ∧ last t 0 = none ∧ w.proc.decl.nativeLeaf.isNone ∧ w.worker.entry = C.label 0 ∧
  w.next 0 (inputs w.proc)
instance : Decidable (Initial w t) := by unfold Initial; infer_instance

structure Valid (schema : Schema) (w : Context) (t : Table) : Prop where
  start : Initial w t
  sites : ∀ pc, w.active pc → PairAt schema w t pc

def validate (schema : Schema) (w : Context) (t : Table) : Result (PLift (Valid schema w t)) := do
  if ready : Initial w t then
    let all ← Certification.all (pair schema w t) w.labels
    return ⟨ready,fun pc valid => all.down pc (Context.considered valid)⟩
  else throw s!"{w.proc.decl.name}: unsupported C owner entry"

structure Certificate (u : Inventory) (key : Key) where
  root : Context
  selected : u.lookup key = some root
  table : Table
  checked : Valid u.schema (extend root table) table

def certify (u : Inventory) (key : Key) : Result (Certificate u key) :=
  match selected : u.lookup key with
  | none => .error s!"{key.1}: missing owner worker '{key.2}'"
  | some w => do
    let table := hints w
    let valid ← validate u.schema (extend w table) table
    return ⟨w,selected,table,valid.down⟩

structure Public (u : Inventory) (name : String) (wrap : Vive.C.Mapped.Wrapper) where
  worker : Certificate u (name,wrap.call.target)
  form : Form wrap worker.root
  plain : wrap.errors = none

def attach (u : Inventory) (name : String) (wrap : Vive.C.Mapped.Wrapper) : Result (Public u name wrap) := do
  let cert ← certify u (name,wrap.call.target)
  if h : Form wrap cert.root ∧ wrap.errors = none then return ⟨cert,h.1,h.2⟩
  else throw "inconsistent public owner worker signature"

end Vive.Core.Native.MappedC.Owners
