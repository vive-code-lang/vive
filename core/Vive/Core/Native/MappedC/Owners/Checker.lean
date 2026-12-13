-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Owners.Rules
import Vive.Core.Native.MappedC.Bodies.Entry

/-! Check the source and emitted C along each edge of the private
owner worker. Every nested read is supplied by the allocation
mode or by a preceding store. -/
namespace Vive.Core.Native.MappedC.Owners

open Bodies (Context Inventory Key Form inputs results)
open Vive.C.Mapped.Body (Block)

private def read? (t : Table) (pc dst src : Nat) (i : UInt64) (y : Nat) (b : Block) :
    Option (PLift (Read t pc dst src i y b)) :=
  let fall := match b with | .owner (.load _ _ _ _ no) => no | _ => none
  if eq : b = .owner (.load dst src (.lit i) (C.label y) fall) then some ⟨eq.symm ▸ .direct⟩
  else match last t pc with
  | none => none
  | some saved =>
    if ok : last t pc = some ⟨src,i,saved.value⟩ ∧ b = .assign dst (.value saved.value) (C.label y) then
      some ⟨ok.2.symm ▸ .cached ok.1⟩
    else none

private def rejection : Block → Option String
  | .owner (.store _ _ _ _ f) => f
  | _ => none

private def special (schema : Schema) (w : Context) (t : Table) (pc : Nat) (b : Block) :
    (i : Instr) → Option (PLift (Rule schema w t pc i b))
  | .ret ok =>
    if eq : b = .ret ok ∧ results w.proc ok ⊆ w.row pc ∧ clear t pc then
      some ⟨eq.1.symm ▸ .done eq.2.1 eq.2.2⟩
    else none
  | .step (.alloc d (.lit size)) y n => do
    let mode := allocationMode b
    if eq : b = .owner (.allocate mode d (.lit size) (C.label y) (C.label n)) ∧ allocates w t pc d mode size y n then
      return ⟨eq.1.symm ▸ .allocate eq.2⟩
    else none
  | .step (.fromWords d xs) y n => do
    if h : b = .owner (.fromWords d xs (C.label y) (C.label n)) ∧ initializes w t pc d xs y n then
      return ⟨h.1.symm ▸ .fromWords h.2⟩
    else none
  | .step (.store d (.lit i) x) y _ => do
    let p ← (plans t pc).live.lookup d
    let no := rejection b
    if eq : b = .owner (.store d (.lit i) x (C.label y) no) ∧ stores w t pc p d i x y then
      return ⟨eq.1.symm ▸ .store eq.2⟩
    else none
  | .step (.load dst d (.lit i)) y _ => do
    let p ← (plans t pc).live.lookup d
    if ok : loads w t pc p dst d i y then
      let read ← read? t pc dst d i y b
      return ⟨.load ok read.down⟩
    else none
  | .step (.load dst d i) y n => do
    let p ← (plans t pc).live.lookup d
    if ok : checks w t pc p dst d i y n ∧ b = .owner (.load dst d i (C.label y) (some (C.label n))) then
      return ⟨ok.2.symm ▸ .checked ok.1⟩
    else none
  | .step (.move src dst) y _ => do
    let p ← (plans t pc).live.lookup src
    if ok : transfers w t pc p src dst y ∧ b = .assign dst (.value (.reg src)) (C.label y) then
      return ⟨ok.2.symm ▸ .move ok.1⟩
    else none
  | .step (.drop d) y _ => do
    let p ← (plans t pc).live.lookup d
    if eq : b = .owner (.drop d (C.label y)) ∧ releases w t pc p d y then
      return ⟨eq.1.symm ▸ .drop eq.2⟩
    else none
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
