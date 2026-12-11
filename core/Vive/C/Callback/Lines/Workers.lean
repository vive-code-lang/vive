-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Simulation
import Vive.C.Callback.Workers
import Vive.C.Callback.Workers.Symbolic

/-! Interpret the actual C worker selected by the trampoline. The stack receiver’s fields, the supplied byte descriptor and the uninitialized result form the worker’s parameter cells. Their final values determine the edited receiver and staged reply. -/
namespace Vive.C.Callback.Lines

open Views (Descriptor Heap)
open Core.Reference (Value ByteView)
open Workers (Cell Slots Mode Program)
def Ready (u : TranslationUnit) (n : Nat) := Workers.budget (Workers.program u) ≤ n

abbrev State := Slots UInt64 Descriptor

def descriptor (v : ByteView) : Descriptor := ⟨address v,v.length.toUInt64⟩

def stage (slot : Option W) : Cell W V := slot.elim .vacant .word

def args (self : Slots W V) (data : V) (val : Option W := none) := self ++ [.bytes data,stage val]

def field : Value → Cell UInt64 Descriptor
  | .word w => .word w
  | _ => .vacant

/-- The empty record has an explicit zero-initialized placeholder
    byte. Its trivial destructor leaves that storage in place. -/
def state : Represent State
  | some (.record []) | none => [.word 0]
  | some (.record fields) => fields.map field
  | _ => []

def modes (alias : String) (k : Nat) : List Mode := [⟨.record alias k,true⟩,⟨.bytes,false⟩,⟨.word,true⟩]

def Port.alias (l : Port u sym s t) := l.image.signature.receiver.ty.base

abbrev Linked.alias (l : Linked text u sym s t) := l.toPort.alias

def machine (u : TranslationUnit) (n : Nat) : Machine Pointer State := fun target values ctx => do
  let [.view ptr size] := values | none
  let decl ← Callback.worker u.definitions target
  let tys ← Workers.endpoint (Workers.layout u.declarations) decl
  let out ← Workers.invoke u Workers.pure_ n target tys (args ctx ⟨ptr,size.toUInt64⟩)
  let result_ := out.returned
  return (⟨result_.status,(←result_.slots.getLast?).word?⟩,result_.slots.take ctx.length)

structure Frame (l : Port u sym s t) (count : Nat) : Prop where
  callback : Workers.endpoint (Workers.layout u.declarations) l.image.signature = some (modes l.alias count)
  enclosing : Workers.endpoint (Workers.layout u.declarations) l.image.adapter.worker = some (modes l.alias count)

instance : Decidable (Frame l k) := decidable_of_iff' _
  ⟨fun h => And.intro h.callback h.enclosing,fun ⟨a,b⟩ => ⟨a,b⟩⟩

variable {l : Port u sym s t}

theorem Frame.call (h : Frame l k) {before_ after_ : State} (same : before_.length = after_.length)
    (ran : Workers.invoke u Workers.pure_ n t.worker (modes l.alias k) (args before_ (descriptor part)) =
      some ⟨⟨tag,args after_ (descriptor part) slot⟩,events⟩) :
    machine u n t.worker [input part] before_ = some (⟨tag,slot⟩,after_) := by
  simp only [machine,input,l.image.worker,h.callback,bind,Option.bind]
  change (do
    let out ← Workers.invoke u Workers.pure_ n t.worker (modes l.alias k) (args before_ (descriptor part))
    pure (Report.mk out.returned.status (←out.returned.slots.getLast?).word?,out.returned.slots.take before_.length)) = _
  rw [ran]
  cases slot <;> simp [args,stage,Workers.Cell.word?,same]

end Vive.C.Callback.Lines
