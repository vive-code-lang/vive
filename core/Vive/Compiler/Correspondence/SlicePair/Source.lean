-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Delegation
import Vive.Compiler.Correspondence.Whole

/-! Bind a selected adapter to the original child declaration,
    including method selection under its concrete type arguments. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core
open Slices (Projection)

def kinds := [Kind.split,.splitChild,.ranges,.rangesChild,.window,.windowChild]
def source? : Option Frame.Source → Option (Projection × Kind)
  | some s => do
    let proj ← s.slice?
    guard proj.original?.isNone
    let kind ← kinds.find? (proj.worker.name.endsWith ·.suffix)
    return (proj,kind)
  | _ => none

structure Origin (s : Projection) (k : Kind) where
  proc : Proc
  origin : String
  name : String
  handler : Proc
  member : proc ∈ s.source.scope.procs
  children : (ExclusiveSlices.children proc).length = k.roles
  mapped : s.source.targets[proc.name]? = some (origin,name)
  wrapper : name ++ k.suffix = s.worker.name
  found : s.scope.resolve origin name = .ok handler

private def origin? (s : Projection) (k : Kind) : Option (Origin s k) :=
  s.source.scope.procs.attach.findSome? fun ⟨proc,mem⟩ =>
    match mapped : s.source.targets[proc.name]? with
    | some (origin,name) =>
      if h : name ++ k.suffix = s.worker.name ∧ (ExclusiveSlices.children proc).length = k.roles then
        match found : s.scope.resolve origin name with
        | .ok target => some ⟨proc,origin,name,target,mem,h.2,mapped,h.1,found⟩
        | _ => none
      else none
    | _ => none

structure Bound (s : Projection) (k : Kind) (ctx : Selection.Context) (p : Checked) (q : CheckedProc) where
  source : Origin s k
  selected : Selected k (source.proc.args.length - k.roles) p q
  instance_ : ProcInstance
  picked : Selection.instanceOf ctx.named q.decl.name = some instance_
  method : ProcInstance
  binding : ctx.linked.selectMethod (.ofCall source.handler.name instance_.types []) = .ok method
  handler : Selection.instanceOf ctx.named selected.name = some method

def bindWorker (s : Projection) (k : Kind) (ctx : Selection.Context) (p : Checked) (q : CheckedProc) :
    Result (Bound s k ctx p q) := do
  let some src := origin? s k | throw s!"missing pair declaration at {s.worker.name}"
  let n := src.proc.args.length - k.roles
  let some worker := selected? p q k n | throw s!"different pair adapter at {s.worker.name}"
  match picked : Selection.instanceOf ctx.named q.decl.name with
  | none => throw "missing selected grant"
  | some inv =>
    match binding : ctx.linked.selectMethod (.ofCall src.handler.name inv.types []) with
    | .error e => throw e
    | .ok method =>
      if h : Selection.instanceOf ctx.named worker.name == some method then
        return ⟨src,worker,inv,picked,method,binding,eq_of_beq h⟩
      throw s!"different grant handler at {s.worker.name}"

variable {v : Selection.Validation src linked graph named root}

def Covered (m : Whole.Member catalog v) := ∀ s k, source? m.authored = some (s,k) → Nonempty (Bound s k v.context graph m.actual)

private def members : (ms : List (Whole.Member catalog v)) → Result (PLift (∀ m ∈ ms, Covered m))
  | [] => .ok ⟨by simp⟩
  | m::ms => do
    let rest ← members ms
    match h : source? m.authored with
    | none => return ⟨List.forall_mem_cons.mpr ⟨by simp [Covered,h],rest.down⟩⟩
    | some (s,k) =>
      let ok ← bindWorker s k v.context graph m.actual
      return ⟨List.forall_mem_cons.mpr ⟨(by intro t l eq; cases Option.some.inj (h.symm.trans eq); exact ⟨ok⟩),rest.down⟩⟩

def Certified (c : Whole.Certificate catalog v) := ∀ m ∈ c.members, Covered m
def certify (c : Whole.Certificate catalog v) : Result (PLift (Certified c)) := members c.members
theorem Certified.member {c : Whole.Certificate catalog v} (h : Certified c) (mem : m ∈ c.members)
    (at_ : source? m.authored = some (s,k)) : Nonempty (Bound s k v.context graph m.actual) := h m mem s k at_

end Vive.Compiler.Correspondence.SlicePair
