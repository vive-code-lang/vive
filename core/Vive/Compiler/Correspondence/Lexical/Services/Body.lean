-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Calls

/-! Interpret acyclic labelled provider statements as lexical operations.
    Distinct control paths share the expression at their next common
    label. Access failures choose the declared refusal continuation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

private def word : Core.IR.Arg → Scalar
  | .reg i => slot i
  | .lit w => .lit w

private abbrev Read := StateT (Std.HashMap Nat Scalar) (Except String)

private def effect (calls : Calls) (v : Inputs) (visit : Nat → Read Scalar) (op : Core.Op) (yes no : Nat) : Read Scalar := do
  let body ← visit yes
  let bind := fun k x => Scalar.withVar (.slot k) x body
  let access := fun k i mode args => do
    let e ← v.access i mode args
    pure (Scalar.recover k e body (← visit no))
  match op with
  | .call n [] args [] => return (← calls n).invoke args body (← visit no)
  | .set dst a => return bind dst (word a)
  | .move src dst => return bind dst (slot src)
  | .clear i | .drop i => return bind i (.tuple [])
  | .bin op dst a b => return bind dst (.wordOp op (word a) (word b))
  | .cmp cmp a b => return .choose (.compare (cmp.edge true) (word a) (word b)) body (← visit no)
  | .select cmp dst a b x y =>
    return bind dst (.choose (.compare (cmp.edge true) (word a) (word b)) (word x) (word y))
  | .len dst i => return bind dst (← v.access i .length)
  | .byteLoad dst i x fmt => access (.slot dst) i (Access.fromLayout fmt) [word x]
  | .byteStore i x y .u8 => access .subject i .store [word x,word y]
  | .load dst i x => access (.slot dst) i .element [word x]
  | _ => throw "unsupported provider effect"

private def read (calls : Calls) (s : Frame.Script) (v : Inputs) (ret : Return) : Nat → Nat → Read Scalar
  | 0,_ => throw "cyclic provider"
  | fuel+1,pc => do
    if let some ready := (← get)[pc]? then return ready
    let visit := read calls s v ret fuel
    let term ← match s.fetch pc with
      | some (.jump label) => visit label
      | some (.ret ok) => do pure (← ret ok)
      | some (.step op yes no) => effect calls v visit op yes no
      | _ => throw "expected a normal provider exit"
    modify (·.insert pc term)
    return term

def interpret (calls : Calls) (s : Frame.Script) (v : Inputs) (ret : Return) : Result Scalar := do
  if let some f := HostFrame.identify s.frame then
    let next := (external f).invoke (List.range f.formals.length) (← ret true) (← ret false)
    return v.bind next
  return v.bind (← (read calls s v ret s.forms.size 0).run' {})

def fromScripts (lookup : String → Result Frame.Script) : Nat → Calls
  | 0,_ => .error "recursive supplied provider"
  | fuel+1,name => do
    let script ← lookup name
    if let some f := HostFrame.identify script.frame then return external f
    unless script.frame.args.all (·.ty == .word) do throw "expected a word helper"
    let roles := WordRole.ofProc script.frame
    let body ← interpret (fromScripts lookup fuel) script (parameters roles) (reply roles)
    return ⟨roles,body⟩

end Services

end Vive.Compiler.Correspondence.Lexical
