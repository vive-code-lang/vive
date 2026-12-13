-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Parser
import Vive.C.Mapped.Order
import Vive.C.Export
import Vive.Core.IR.Program
import Vive.Core.HostEntry
import Vive.Core.HostEntry.Carrier
import Vive.Core.Native.CSignatures
import Vive.HostView.CBinding

/-!
# Check the issued public wrapper against the application's C binding

An application's record type and its selected owners come from the
binding. Its logical fields come from the selected Core declaration.
Each logical member and count belongs to a declared owner. Match the
result of the independent C reader to those physical requirements.
-/
namespace Vive.Core.Native.MappedC
open Vive.C.Mapped (Place Path Field RecordProfile Kind Input Wrapper Guards)
open Vive.HostView.C (Binding)

def path (text : String) : Path := if text == "self" then [] else text.splitOn "."

private def typeName (b : Binding) (n : String) : Result String :=
  match b.typeName? n with
  | none => .error s!"missing C type for '{n}'"
  | some t => .ok t

def profile (rs : List Record) (b : Binding) (which : String) : Result RecordProfile := do
  let some r := rs.find? (·.name == which) | throw s!"unknown host record '{which}'"
  let ctype ← typeName b which
  let fields ← r.fields.mapM fun f => do
    let some member := b.field? which f.name | throw s!"missing C member for '{which}.{f.name}'"
    let count := match member.access with | .count n => some (path n) | _ => none
    return Vive.C.Mapped.Field.mk f.name (path member.path) count
  return ⟨ctype,b.owners[which]?.map (List.map path),fields⟩

def kind (rs : List Record) (b : Binding) : Ty → Result Kind
  | .word => .ok .word
  | .boolean => .ok .flag
  | .host (.record name) => do return .record (← profile rs b name)
  | .host (.slice (.record name)) => do return .sequence (← typeName b name)
  | .host (.slice .text) => .ok (.sequence "vv_bytes")
  | .host .text | .bytes => .ok (.bytes false)
  | .mutbytes => .ok (.bytes true)
  | .packedBytes writable _ => .ok (.bytes writable)
  | _ => .error "parameter outside the mapped C profile"

def shape (rs : List Record) (b : Binding) (q : CheckedProc) : Result (List Kind × Nat) := do
  let (args,results) := q.decl.args.span (·.live)
  let inputs ← args.mapM (kind rs b ∘ (·.ty))
  unless results.all (fun s => !s.live && s.ty == .word && q.decl.liveOnExit true s) do
    throw "expected fresh word results after the mapped inputs"
  return (inputs,results.length)

def covered : Kind → Prop
  | .record p => p.covered
  | _ => True

instance : Decidable (covered k) := by cases k <;> unfold covered <;> infer_instance

/-- The profile has fresh words on success, in physical order. Check
    the struct members and the refusal mask independently of the emitter. -/
def memberNames (p : Proc) : List String :=
  let label := p.hostLabel
  (p.args.filter (!·.live)).zipIdx.map fun (s,i) => foreignField (label s.name) i

def errorSlots (p : Proc) (byValue : Bool) : Option (List (Option Nat)) := do
  guard byValue
  let slots := p.withHostExit false p.args.length fun live =>
    (p.args.zipIdx.filter (!·.1.live)).map fun (s,i) => if live s then some i else none
  guard (slots.any (·.isSome))
  return slots

structure Image (rs : List Record) (b : Binding) (q : CheckedProc) (symbol : String)
    (byValue : Bool) (text : String) where
  args : List Kind
  count : Nat
  declared : shape rs b q = .ok (args,count)
  owners : ∀ arg ∈ args, covered arg
  wrapper : Wrapper
  parsed : Vive.C.Mapped.Parser.parse args text = some wrapper
  param : wrapper.head.inputs.map Input.kind = args
  output : wrapper.head.outputs.length = count
  name : wrapper.head.name = symbol
  style : wrapper.byValue = byValue
  actuals : wrapper.call.actuals.length = args.length+count
  staged : wrapper.call.staged.length = count
  ordered : wrapper.checks.ordered wrapper.footprints
  checks : Guards.Complete wrapper.checks wrapper.footprints
  members : byValue → wrapper.head.outputs.map (·.name) = memberNames q.decl
  errors : wrapper.errors = errorSlots q.decl byValue

def inspect (rs : List Record) (b : Binding) (q : CheckedProc) (symbol : String)
    (byValue : Bool) (text : String) : Result (Image rs b q symbol byValue text) :=
  match d : shape rs b q with
  | .error why => .error why
  | .ok (args,n) =>
    if storage : ∀ arg ∈ args, covered arg then
      match parsed : Vive.C.Mapped.Parser.parse args text with
      | none => .error "expected a complete mapped host wrapper"
      | some w =>
        if s : w.head.inputs.map Input.kind = args ∧ w.head.outputs.length = n ∧ w.head.name = symbol ∧
            w.byValue = byValue ∧ w.call.actuals.length = args.length+n ∧ w.call.staged.length = n then
          if checks : w.checks.ordered w.footprints ∧ w.checks.Complete w.footprints then
            if reply : (byValue → w.head.outputs.map (·.name) = memberNames q.decl) ∧
                w.errors = errorSlots q.decl byValue then
              .ok ⟨args,n,d,storage,w,parsed,s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2,checks.1,checks.2,reply.1,reply.2⟩
            else .error "mapped result members differ from the declared outputs"
          else .error "mapped wrapper guards differ from the declared footprint"
        else .error "incorrect declaration or call arity in the mapped wrapper"
    else .error "mapped field or count outside its declared owner"

structure Public (rs : List Record) (b : Binding) (q : CheckedProc) (byValue : Bool) (unit : Vive.C.Export) where
  text : String
  last : unit.unit.definitions.getLast? = some text
  image : Image rs b q unit.symbol byValue text

def read (rs : List Record) (b : Binding) (q : CheckedProc) (byValue : Bool) (unit : Vive.C.Export) :
    Result (Public rs b q byValue unit) :=
  match h : unit.unit.definitions.getLast? with
  | none => .error "missing public C definition"
  | some text => do return ⟨text,h,← inspect rs b q unit.symbol byValue text⟩

end Vive.Core.Native.MappedC
