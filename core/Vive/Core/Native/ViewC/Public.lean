-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.HostEntry.Carrier
import Vive.C.Views.Public.Parser
import Vive.C.Export
import Vive.Core.IR.Program
import Vive.Core.HostEntry

/-! Check the complete public C wrapper against the source worker's
    logical argument positions and required interval policy. -/
namespace Vive.Core.Native.ViewC
open C.Views
open C.Views.Public (Wrapper)

def kind? (ty : Ty) : Option C.Views.Kind :=
  match ty.octetCarrier with
  | .word => some .word
  | .bytes => some (.bytes false)
  | .mutbytes => some (.bytes true)
  | _ => none

def carriedWords (d : Proc) :=
  (d.takenInputs?.getD []).any d.yes.contains && d.args.all (fun s => s.live && s.ty == .word)

def shape (q : CheckedProc) : Option (List C.Views.Kind × Nat) := do
  let (args,res) := q.decl.args.span (·.live)
  guard (args.any (fun s => s.ty.octetCarrier.isByteView || s.hostEdit) || carriedWords q.decl)
  let inputs ← args.mapM (kind? ∘ (·.ty))
  guard (res.all fun s => !s.live && s.ty == .word && q.decl.liveOnExit true s)
  return (inputs,res.length)

def footprints (q : CheckedProc) (value : Bool) :=
  (shape q).map fun (inputs,n) => C.Views.regions inputs (if value then 0 else n)

structure Public (q : CheckedProc) (symbol : String) (value : Bool) (product : C.Export) where
  text : String
  last : C.Views.Public.lastDefinition product.unit.definitions = some text
  wrapper : Wrapper
  parsed : C.Views.Public.Parser.parse text = some wrapper
  scalars : ¬q.decl.args.any Slot.hostEdit
  named : wrapper.name = symbol
  result : wrapper.byValue = value
  layout : shape q = some (wrapper.inputs.map C.Views.Mode.kind,wrapper.outputs.length)
  errors : wrapper.errors = q.decl.errorSlots value
  checks : Coverage wrapper.regions wrapper.grouped wrapper.tests

def inspect (q : CheckedProc) (symbol : String) (value : Bool) (product : C.Export) :
    Result (Public q symbol value product) := do
  if edited : q.decl.args.any Slot.hostEdit then
    throw "the public byte-view reader cannot check an edited word pointer"
  else match last : C.Views.Public.lastDefinition product.unit.definitions with
  | none => throw "missing C definition"
  | some text =>
    match parsed : C.Views.Public.Parser.parse text with
    | none => throw "unrecognized byte-view wrapper"
    | some w =>
      if form : w.name = symbol ∧ w.byValue = value ∧ shape q = some (w.inputs.map C.Views.Mode.kind,w.outputs.length) ∧
          w.errors = q.decl.errorSlots value then
        if guards : Coverage w.regions w.grouped w.tests then
          return ⟨text,last,w,parsed,edited,form.1,form.2.1,form.2.2.1,form.2.2.2,guards⟩
        else throw "incomplete or excessive byte-range tests"
      else throw "different public input or result layout"

def preflight (unit : C.Export) (a : Addresses) (helpers := C.Views.Helpers.specified) : Option Bool := do
  let w ← C.Views.Public.Parser.parse (← C.Views.Public.lastDefinition unit.unit.definitions)
  return allowed a w.grouped w.tests helpers

theorem Public.regions (v : Public q symbol value product) : footprints q value = some v.wrapper.regions := by
  simp only [footprints,v.layout,Wrapper.regions,v.result]; rfl

/-- The checks in the emitted definition are necessary and sufficient
    for addressability and exclusive access in the declared ABI. -/
theorem Public.admits (v : Public q symbol value product) (a : Addresses) :
    preflight product a = some true ↔ ∃ rs, footprints q value = some rs ∧ Admitted a rs := by
  simp [preflight,v.last,v.parsed,v.regions,v.checks.exact]

end Vive.Core.Native.ViewC
