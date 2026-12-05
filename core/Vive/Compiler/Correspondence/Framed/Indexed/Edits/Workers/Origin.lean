-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Names
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Result
import Vive.Compiler.Correspondence.Framed.ClosureFrames
import Vive.Core.Reference.Provider.Attempt

/-! The named fields and subscripts of a parsed store describe the
    path executed by its private resident editor. Each read, edit
    and return is checked in the selected graph. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open FrameOccupancy.Composition (layout Shaped)

def contract (s : ResidentSource) (row item : Ty) :=
  [("row",row)] ++ s.arguments.map (·,Ty.word) ++ [("value",item)]

def formals (q : CheckedProc) := q.decl.args.map fun f => (f.name,f.ty)

structure Editor (s : ResidentSource) (p : Checked) (q : CheckedProc) (row item : Ty) (route : Path) : Prop where
  inputs : formals q = contract s row item
  source : Spells p.records q.decl.origin row (workerPath s) route item
  execution : Executable p q route (arity s)

def Valid (s : ResidentSource) (p : Checked) (q : CheckedProc) := ∃ row item route, Editor s p q row item route

def editor (s : ResidentSource) (p : Checked) (q : CheckedProc) : Result (PLift (Valid s p q)) := do
  let some first := q.decl.args.head? | throw "missing resident argument"
  let some last := q.decl.args.getLast? | throw "missing resident replacement"
  if args : formals q = contract s first.ty last.ty then
    let path ← parse p.records q.decl.origin first.ty last.ty (workerPath s)
    let ran ← execute p q path.val (arity s)
    return ⟨_,_,_,args,path.property,ran.down⟩
  else throw "different resident editor arguments"

/-- The selected row survives either exit. Success consumes exactly
    the inputs taken without a result. Refusal restores the entry mask. -/
abbrev Retains (r : EditCall.Relay) (q : CheckedProc) :=
  q.decl.args.map (fun x => (x.name,x.live)) = r.signature.formals.map (fun x => (x.name,x.live)) ∧
  ∀ x ∈ q.decl.args,
    q.decl.liveOnExit true x = ((x.live && !r.callee.frame.logical.get!.consumed.contains x.name) ||
      r.callee.frame.logical.get!.success.contains x.name) ∧ q.decl.liveOnExit false x = x.live

def Recognized (p : Checked) (q : CheckedProc) : FrameOrigin → Prop
  | .resident s .. => Valid s p q
  | .relay r => Retains r q
  | _ => True

def certify (p : Checked) (q : CheckedProc) : (o : FrameOrigin) → Result (PLift (Recognized p q o))
  | .resident s .. => editor s p q
  | .authored => .ok ⟨True.intro⟩
  | .relay r => if h : Retains r q then .ok ⟨h⟩ else .error "different resident forwarding frame"
  | .adapter _ => .ok ⟨True.intro⟩
  | .lifted .. => .ok ⟨True.intro⟩

theorem Editor.runs {x : Input} (h : Editor s p q row item route)
    (typed : Shaped p.records (layout p.records row) x.storage) :
    x.Runs p q route (arity s) := h.execution.runs h.source.shape typed

/-- Every oracle observes the same completed result at the original
    argument prefix. Local slots beyond that prefix are private. -/
theorem Input.Runs.unique {x : Input} (h : x.Runs p q path n) :
    ∃ ok row val returned, Resulting x.storage x.item (ords x.numbers path) ok row val ∧
      Prefix (publicSlots n x.numbers row val) returned ∧
      ∀ σ (oracle : Provider.Oracle σ) host out after final,
        Provider.Execution p x.policy oracle (Machine.frame q (x.args n)) [] x.mem host out after final ↔
          out = .returned ok returned ∧ after = x.mem ∧ final = host := by
  obtain ⟨ok,row,val,_,wanted,slots,done,pref⟩ := h
  exact ⟨ok,row,val,slots,wanted,pref,fun _ _ _ _ _ _ => Provider.Execution.ordinary_iff done⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
