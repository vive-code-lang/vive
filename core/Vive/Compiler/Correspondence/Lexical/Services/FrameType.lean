-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Encoding
import Vive.Compiler.Correspondence.Lexical.Services.Body

/-! Interpret an ordinary supplied call through its declared inputs and
    conditional outputs. Its internal sum has a refusal arm and a
    success arm, with active output words in formal order. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

structure FrameType where
  params : Borrowed.Formals
  exits : Split

def words (n : Nat) := Shape.row (List.replicate n .word)

def FrameType.read (decl : Core.Proc) : Result FrameType := do
  let (inputs,outputs) := decl.args.span (·.live)
  let params ← inputs.mapM fun arg => match arg.ty with
    | .word => pure Borrowed.Formal.word
    | .span => pure (.view arg.name .words)
    | .bytes => pure (.view arg.name .bytes)
    | .mutbytes => pure (.view arg.name .mutableBytes)
    | _ => throw s!"unsupported input '{arg.name}'"
  unless outputs.all (fun arg => !arg.live && arg.ty == .word) do throw "expected trailing word outputs"
  let placed := fun (xs : List Core.Slot) (live : List String) =>
    xs.zipIdx.filterMap (fun (x,i) => if x.ty == .word && live.contains x.name then some i else none)
  let arm := fun (tag : UInt64) (names : List String) => ExitMap.mk tag (placed outputs names) (placed inputs names)
  return ⟨params,outputs.length,arm 1 decl.yes,arm 0 decl.no⟩

def FrameType.outputs (t : FrameType) (ok : Bool) := t.exits.fields ok t.params.length

def FrameType.shape (t : FrameType) := Shape.choice [words (t.outputs false).length,words (t.outputs true).length]

def FrameType.views (t : FrameType) : Inputs :=
  {views := t.params.zipIdx.filterMap (fun (f,i) => match f with
    | .word => none
    | .view name _ => some (i,{name}))}

def FrameType.answer (t : FrameType) (ok : Bool) :=
  Scalar.variant (if ok then 1 else 0) t.exits.capacity ((t.outputs ok).map slot)

def FrameType.rebind (t : FrameType) (args : List Nat) (ok : Bool) (tail : Scalar) :=
  ((t.outputs ok).zipIdx).foldr (fun (place,i) body =>
    let lane := Scalar.project ⟨1+i,.atom .word⟩ (.var .subject)
    .withVar (.slot args[place]!) lane body) tail

private def viewArgs (v : Inputs) (index : Nat) (win : Option Core.CallWindow) : Result (Loan × List Scalar) := do
  let some descriptor := v.views.lookup index | throw s!"unknown view at formal {index}"
  match descriptor.bounds,win with
  | none,none => return (⟨descriptor.name,false⟩,[])
  | some (a,b),none => return (⟨descriptor.name,true⟩,[a,b])
  | none,some r =>
    let lo := word r.start
    let stop := if r.start matches .lit 0 then word r.count else .wordOp .add lo (word r.count)
    return (⟨descriptor.name,true⟩,[lo,stop])
  | _,_ => throw "nested view bounds"

/-- Keys for separately declared providers occupy a distinct namespace. -/
def serviceKey (n : String) := ":provider:" ++ n

def serviceName? (key : String) :=
  let mark := serviceKey ""
  if key.startsWith mark then some (key.drop mark.length) else none

def FrameType.invoke (t : FrameType) (name : String) (v : Inputs) (args : List Nat) (ws : List Core.CallWindow)
    (yes no : Scalar) : Result Scalar := do
  unless t.params.length+t.exits.width = args.length do throw "wrong number of provider actuals"
  let mut loans := []
  let mut values := []
  for (p,k) in t.params.zipIdx do
    match p with
    | .word => values := slot args[k]! :: values
    | .view _ _ =>
      let (loan,fields) ← viewArgs v args[k]! (ws.find? (·.position == k))
      loans := loan :: loans
      values := fields.reverse ++ values
  let call := Scalar.invoke (.procedure (serviceKey name) loans.reverse) values.reverse
  let tag := Scalar.project ⟨0,.atom .word⟩ (.var .subject)
  return .withVar .subject call (.choose tag (t.rebind args true yes) (t.rebind args false no))

def Scripts.signature (find : Scripts) (name : String) : Result FrameType := do
  FrameType.read (← find name).frame

def Scripts.native (find : Scripts) (key : String) :=
  (find key).toOption.bind (fun s => HostFrame.identify s.frame)

def invoke (sig : Core.Proc) (name : String) (v : Inputs) (args : List Nat) (ws : List Core.CallWindow)
    (yes no : Scalar) : Result Scalar := do
  if let some f := HostFrame.identify sig then
    unless ws.isEmpty do throw "expected native word arguments"
    return (external f).invoke args yes no
  (← FrameType.read sig).invoke name v args ws yes no

def Scripts.call (find : Scripts) (v : Inputs) : Call := fun n args ws yes no => do
  invoke (← find n).frame n v args ws yes no

end Services

end Vive.Compiler.Correspondence.Lexical
