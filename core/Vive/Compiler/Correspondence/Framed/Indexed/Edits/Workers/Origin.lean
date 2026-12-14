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

def contract (s : EditorSource) (row item : Ty) :=
  [("row",row)] ++ s.arguments.map (·,Ty.word) ++ [("value",item)]

def formals (q : CheckedProc) := q.decl.args.map fun f => (f.name,f.ty)

structure Editor (s : EditorSource) (p : Checked) (q : CheckedProc) (row item : Ty) (route : Path) : Prop where
  inputs : formals q = contract s row item
  source : Spells p.records q.decl.layoutSite row (workerPath s) route item
  execution : Executable p q route s.remaining

def Valid (s : EditorSource) (p : Checked) (q : CheckedProc) := ∃ row item route, Editor s p q row item route

def editor (s : EditorSource) (p : Checked) (q : CheckedProc) : Result (PLift (Valid s p q)) := do
  let some first := q.decl.args.head? | throw "missing resident argument"
  let some last := q.decl.args.getLast? | throw "missing resident replacement"
  if args : formals q = contract s first.ty last.ty then
    let path ← parse p.records q.decl.layoutSite first.ty last.ty (workerPath s)
    let ran ← execute p q path.val s.remaining
    return ⟨_,_,_,args,path.property,ran.down⟩
  else throw "different resident editor arguments"

def WorkerExits (masks : Analysis.NameIndex (Option (Bool × Bool))) (q : CheckedProc) :=
  ∀ x ∈ q.decl.args, (q.decl.liveOnExit true x,q.decl.liveOnExit false x) =
    (masks.get (SourceSlots.operandLabel x.name)).getD (x.live,x.live)

instance (masks : Analysis.NameIndex (Option (Bool × Bool))) (q : CheckedProc) : Decidable (WorkerExits masks q) := by
  unfold WorkerExits
  infer_instance

abbrev Retains (r : EditCall.Relay) (q : CheckedProc) :=
  q.decl.args.map (fun x => (x.name,x.live)) = r.signature.formals.map (fun x => (x.name,x.live)) ∧
  WorkerExits r.callee.forwarded q

/-- Each forwarded, uniquely named place has the occupancy prescribed
    by the original masks, even when only one exit returns it. -/
theorem Retains.exits (h : Retains r q) (inside : f ∈ r.callee.frame.formals)
    (unique : ∀ g ∈ r.callee.frame.formals, g.name = f.name → g = f)
    (arg : x ∈ q.decl.args) (key : SourceSlots.operandLabel x.name = f.name) :
    (q.decl.liveOnExit true x,q.decl.liveOnExit false x) =
      (r.callee.frame.ok.occupied f,r.callee.frame.err.occupied f) := by
  rw [h.2 x arg,key]
  change ((r.callee.frame.formals.find? fun g => g.name == f.name).map _).getD _ = _
  cases found : r.callee.frame.formals.find? (fun g => g.name == f.name) with
  | none => simpa using List.find?_eq_none.mp found f inside
  | some g =>
    cases unique g (List.mem_of_find?_eq_some found) (eq_of_beq (List.find?_some (p := fun g : Source.Formal => g.name == f.name) found))
    rfl

/-- The byte writer is checked against its independently read opening, write,
    and close (or the next editor). Every operand is retained on either exit. -/
abbrev RetainsOctets (sig : Source.Signature) (q : CheckedProc) :=
  q.decl.args.map (fun x => (x.name,x.live)) = sig.formals.map (fun x => (x.name,x.live)) ∧
  ∀ x ∈ q.decl.args, q.decl.liveOnExit true x = x.live ∧ q.decl.liveOnExit false x = x.live

def Recognized (p : Checked) (q : CheckedProc) : FrameOrigin → Prop
  | .resident s .. => Valid s p q
  | .octets _ sig => RetainsOctets sig q
  | .relay r => Retains r q
  | _ => True

def certify (p : Checked) (q : CheckedProc) : (o : FrameOrigin) → Result (PLift (Recognized p q o))
  | .resident s .. => editor s p q
  | .authored | .siblings .. => .ok ⟨True.intro⟩
  | .octets _ sig => if h : RetainsOctets sig q then .ok ⟨h⟩ else .error "different octet editor frame"
  | .relay r => if h : Retains r q then .ok ⟨h⟩ else .error "different resident forwarding frame"
  | .adapter _ => .ok ⟨True.intro⟩
  | .lifted .. => .ok ⟨True.intro⟩

theorem Editor.runs {x : Input} (h : Editor s p q row item route)
    (typed : Shaped p.records (layout p.records row) x.storage) :
    x.Runs p q route s.remaining := h.execution.runs h.source.shape typed

/-- Every oracle observes the same completed result at the original
    argument prefix. Local slots beyond that prefix are private. -/
theorem Input.Runs.unique {x : Input} (h : x.Runs p q path n) :
    ∃ ok row val returned, Guarded x.numbers x.storage x.item path ok row val ∧
      Prefix (publicSlots n x.numbers row val) returned ∧
      ∀ σ (oracle : Provider.Oracle σ) host out after final,
        Provider.Execution p x.policy oracle (Machine.frame q (x.args n)) [] x.mem host out after final ↔
          out = .returned ok returned ∧ after = x.mem ∧ final = host := by
  obtain ⟨ok,row,val,_,wanted,slots,done,pref⟩ := h
  exact ⟨ok,row,val,slots,wanted,pref,fun _ _ _ _ _ _ => Provider.Execution.ordinary_iff done⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
