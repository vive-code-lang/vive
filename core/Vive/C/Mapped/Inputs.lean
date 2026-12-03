-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Ranges

/-! The mapped host contract as physical inputs. A record supplies
the address of an application object. A span supplies a pointer and
a count in elements. Text and byte spans count bytes. -/
namespace Vive.C.Mapped

abbrev Path := List String

structure Field where
  name : String
  path : Path
  count : Option Path := none
  deriving DecidableEq, Repr

structure RecordProfile where
  ctype : String
  owners : Option (List Path)
  fields : List Field
  deriving DecidableEq, Repr

namespace RecordProfile

def storage (p : RecordProfile) := p.owners.getD [[]]

def covered (p : RecordProfile) :=
  ∀ f ∈ p.fields, ∀ path ∈ f.path :: f.count.toList, ∃ head ∈ p.storage, head <+: path

instance (p : RecordProfile) : Decidable p.covered := by unfold covered; infer_instance

def counted (p : RecordProfile) (name : String) :=
  p.fields.filterMap fun f => f.count.map fun n => Buffer.counted ⟨name,f.path⟩ ⟨name,n⟩

def footprints (p : RecordProfile) (name : String) : Footprints :=
  let data := p.counted name
  let root := if p.owners.isSome || !data.isEmpty then [Limit.root name] else []
  { inputs := (p.storage.map fun path => ⟨.object ⟨name,path⟩,false⟩) ++ data.map (fun v => ⟨.buffer v,false⟩),
    limits := root ++ data.map Limit.capacity }

end RecordProfile

inductive Kind where
  | word
  | flag
  | record (profile : RecordProfile)
  | sequence (element : String)
  | bytes (edit : Bool)
  deriving DecidableEq, Repr

namespace Kind

def ctype : Kind → String
  | .word => "uint64_t"
  | .flag => "bool"
  | .record p => "const " ++ p.ctype ++ " *"
  | .sequence t => "const " ++ t ++ " *"
  | .bytes edit => if edit then "uint8_t *" else "const uint8_t *"

def descriptor : Kind → Option String
  | .sequence _ => some "vv_slice"
  | .bytes true => some "vv_mutbytes"
  | .bytes false => some "vv_bytes"
  | _ => none

end Kind

structure Input where
  kind : Kind
  name : String
  length : String := ""
  deriving DecidableEq, Repr

def Input.names (i : Input) := if i.kind.descriptor.isSome then [i.name,i.length] else [i.name]

def Input.footprints (i : Input) : Footprints :=
  match i.kind with
  | .word | .flag => {}
  | .record p => p.footprints i.name
  | .sequence _ =>
    let items := Buffer.parameter i.name i.length
    { inputs := [⟨.buffer items,false⟩], limits := [.capacity items] }
  | .bytes edit => {inputs := [⟨.bytes i.name i.length,edit⟩]}

def footprints (args : List Input) (results : List String) : Footprints :=
  let inputs := args.map Input.footprints
  ⟨inputs.flatMap Footprints.inputs,results,inputs.flatMap Footprints.limits⟩

/-- Values available to the worker after the public preflight.
A descriptor contains its original count in elements. -/
inductive Argument where
  | word (v : UInt64)
  | flag (v : Bool)
  | object (record : String) (address : UInt64)
  | sequence (element : String) (address count : UInt64)
  | bytes (edit : Bool) (address length : UInt64)
  deriving Repr, DecidableEq

def Input.value (h : Heap) (i : Input) : Argument :=
  let address := h.address (.object i.name)
  match i.kind with
  | .word => .word (h.argument i.name)
  | .flag => .flag (h.argument i.name != 0)
  | .record p => .object p.ctype address
  | .sequence elem => .sequence elem address (h.argument i.length)
  | .bytes edit => .bytes edit address (h.argument i.length)

end Vive.C.Mapped
