-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Partition
import Vive.Compiler.Rendered.ObjectStorage

namespace Vive.Compiler.Rendered.ObjectStorage
namespace Indexed
open Core
open Native.ObjectC.Managed (Partition)
open C.Service (Profile)
open C.Objects.Managed (Tree Output)

/-- Fixed object arrays suggest where an index may become invalid.
    This endpoint only guides proof search. The certificate checks
    both allocation continuations for every index in the prefix and
    the symbolic execution of the entire remaining interval. -/
def endpoint (g : Checked) :=
  g.procs.foldl (fun num proc =>
    let slots := proc.decl.slots.toArray
    proc.code.foldl (fun n instr =>
      match instr with
      | .step (.pack dst _) .. | .step (.object (.fill dst ..)) .. =>
        match slots[dst]!.ty with
        | .array count _ => max n count
        | _ => n
      | _ => n) num) 0

structure Family (p : Checked) (root : String) (u : C.TranslationUnit) (sym : String) where
  proc : CheckedProc
  named : p.findProc? root = some proc
  signature : accepts proc 1
  cut : Nat
  fuel : Nat
  groups : Profiles u (fun defs => Partition p proc defs sym (initial p) cut fuel)

def Family.get (c : Family p root u sym) (x : UInt64) : Certificate p root u sym [x] where
  proc := c.proc
  named := c.named
  signature := c.signature
  fuel := c.fuel
  primary := c.groups.primary.get x
  covered cfg active := by
    obtain ⟨a⟩ := c.groups.covered cfg active
    exact ⟨a.get x⟩

def Family.trees (c : Family p root u sym) := c.groups.primary.trees

def inspect (p : Checked) (root : String) (u : C.TranslationUnit) (sym : String) (cut := endpoint p)
    (fuel := 100000) : Result (Family p root u sym) :=
  match named : p.findProc? root with
  | none => .error "unknown managed worker"
  | some proc => do
    if sig : accepts proc 1 then
      let all ← profiles u fun ds => Native.ObjectC.Managed.partition p proc ds sym (initial p) cut fuel
      return ⟨proc,named,sig,cut,fuel,all⟩
    throw "expected a single managed scalar input"

def verifyWorker (p : Checked) (l : Native.Lowering) (root : String) (fuel := 100000) :
    Result ((i : UInt64) → Emission p l root [i]) := do
  let compiled ← Emitted.read l
  let family ← inspect p root compiled.unit (l.toModule.symbol root) (fuel:=fuel)
  return fun i => ⟨compiled,family.get i⟩

structure Wrapper (p : Checked) (root : String) (u : C.TranslationUnit) (sym : String) where
  adapter : C.Scalar.Adapter
  parsed : C.Resources.Factory.wrapper u sym = some adapter
  signature : C.Objects.Managed.single adapter 1
  worker : Family p root u adapter.target
  result : ∀ t ∈ worker.trees, scalar t

def Wrapper.get (c : Wrapper p root u sym) (x : UInt64) : Entry p root u sym [x] :=
  ⟨c.adapter,c.parsed,c.signature,c.worker.get x,c.result _ (c.worker.groups.primary.included x)⟩

def entry? (p : Checked) (root : String) (u : C.TranslationUnit) (sym : String) (fuel := 100000) :
    Result (Wrapper p root u sym) :=
  match parsed : C.Resources.Factory.wrapper u sym with
  | none => .error "unknown managed worker adapter"
  | some a => do
    if sig : C.Objects.Managed.single a 1 then
      let worker ← inspect p root u a.target (fuel:=fuel)
      if scalar_ : ∀ t ∈ worker.trees, scalar t then return ⟨a,parsed,sig,worker,scalar_⟩
      throw "result is not a staged scalar"
    throw "expected a single managed adapter input"

abbrev All (req : Request) (p : Checked) (name : String) := (x : UInt64) → Issued req p name [x]

def verify (req : Request) (p : Checked) (name : String) (fuel := 100000) : Result (All req p name) :=
  match h : Objects.specialize req p name with
  | .error e => .error e
  | .ok graph =>
    match emitted : req.emit p name with
    | .error e => .error e
    | .ok code => do
      let entry ← entry? graph name code.unit req.symbol fuel
      return fun i => ⟨graph,h,code,emitted,entry.get i⟩

end Indexed

end Vive.Compiler.Rendered.ObjectStorage
