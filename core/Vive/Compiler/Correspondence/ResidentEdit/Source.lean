-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Caller
import Vive.Compiler.Correspondence.Whole

/-! Identify the handler requested by the original edit.call. The
    wrapper's type arguments select the handler's concrete binding.
    Private names are resolved in the original declaration's module. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core
open Slices (Projection Request)

def request? : Option Authored → Option Projection
  | some (.framed s) => s.slice?.filter fun p =>
    p.original?.isNone && p.source.edits.toList.any (fun (_,target) => target == p.worker.name)
  | _ => none

def target (p : Projection) (r : Request p.source p.worker.name) : Result String := do
  let (origin,name) := p.source.targets[r.handler.name]?.getD (r.proc.origin,r.target)
  return (←p.scope.resolve origin name).name

def represents (origin : ExclusiveSlices.EditOwner) (rep : Kind) (graph : Checked) (q handler : CheckedProc) : Bool :=
  match origin,rep with
  | .buffer,.buffer | .child,.child | .slots,.sparse | .cell,.cell => true
  | .array n,.array k | .ownedArray n,.array k => n == k && q.decl.args.head?.any fun a =>
    match a.ty with | .array count _ => count == n | _ => false
  | .view,.view fmt => handler.decl.args.head?.any fun a => decide ((ObjectShape.ofType graph.records a.ty).toOption = some fmt)
  | _,_ => false

structure Bound (p : Projection) (input : Checked) (named : Selection.Names) (graph : Checked) (q : CheckedProc) where
  request : Request p.source p.worker.name
  marked : p.request? = some request
  name : String
  linked : target p request = .ok name
  invoked : ProcInstance
  selected : Selection.instanceOf named q.decl.name = some invoked
  adapter : Selected graph q
  kind : represents request.kind adapter.kind graph q adapter.proof.call.handler = true
  chosen : ProcInstance
  binding : input.selectMethod (.ofCall name invoked.types []) = .ok chosen
  handler : Selection.instanceOf named adapter.proof.call.name = some chosen

def bindWorker (p : Projection) (input : Checked) (named : Selection.Names) (g : Checked) (q : CheckedProc) : Result (Bound p input named g q) :=
  match r : p.request?, f : Selection.instanceOf named q.decl.name with
  | some req,some inst =>
    match h : target p req with
    | .error e => .error e
    | .ok name =>
      match selected? g q with
      | none => .error s!"different resident adapter at {q.decl.sourceName}"
      | some s =>
        if same : represents req.kind s.kind g q s.proof.call.handler then
          match resolve : input.selectMethod (.ofCall name inst.types []) with
          | .error why => .error why
          | .ok chosen =>
            if want : Selection.instanceOf named s.proof.call.name == some chosen then
              .ok ⟨req,r,name,h,inst,f,s,same,chosen,resolve,eq_of_beq want⟩
            else .error s!"different handler at {req.written}"
        else .error s!"different owner representation at {req.written}"
  | _,_ => .error s!"missing resident declaration at {q.decl.sourceName}"

variable {v : Selection.Validation src linked graph named root}

def Covered (m : Whole.Member catalog v) :=
  ∀ p, request? m.authored = some p → Nonempty (Bound p linked named graph m.actual)

private def members : (ms : List (Whole.Member catalog v)) → Result (PLift (∀ m ∈ ms, Covered m))
  | [] => .ok ⟨by simp⟩
  | m::ms => do
    let rest ← members ms
    match h : request? m.authored with
    | none => return ⟨List.forall_mem_cons.mpr ⟨by simp [Covered,h],rest.down⟩⟩
    | some p =>
      let proof ← bindWorker p linked named graph m.actual
      return ⟨List.forall_mem_cons.mpr ⟨(by intro q eq; cases Option.some.inj (h.symm.trans eq); exact ⟨proof⟩),rest.down⟩⟩

def Certified (c : Whole.Certificate catalog v) := ∀ m ∈ c.members, Covered m

def certify (c : Whole.Certificate catalog v) : Result (PLift (Certified c)) := members c.members

theorem Certified.member {c : Whole.Certificate catalog v} (ok : Certified c)
    (member : m ∈ c.members) (mark : request? m.authored = some p) : Nonempty (Bound p linked named graph m.actual) :=
  ok _ member _ mark

end Vive.Compiler.Correspondence.ResidentEdit
