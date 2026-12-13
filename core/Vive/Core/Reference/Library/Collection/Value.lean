-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Region.Model
import Vive.Core.Reference.Library.Collection.Allocation.Model
import Vive.Core.Reference.Library.Collection.Mutation.Edit
import Vive.Core.Reference.Library.Adapter.Structure

/-! Symbolic values refer to original fields, allocated storage and
    the results of persistent edits. Each update can supply both
    a revised container and a displaced value. -/
namespace Vive.Core.Reference.Library.Collection

open Adapter (Payload Formula)

mutual
inductive Object where
  | arg (name : String)
  | source (s : Source)
  | item (s : Source) (i : Scalar)
  | whole (s : Source)
  | part (s : Source) (i n : Scalar)
  | wordPart (s : Source) (i n : Scalar)
  | region (v : Region)
  | acquired (plan : Demand) (stamp : Nat)
  | bits (n : Scalar)
  | octet (n : Scalar)
  | ref (v : Object)
  | record (members : Members)
  | revised (e : Mutation.Edit) (table : Object) (position : Scalar) (item : Object)
  | removed (e : Mutation.Edit) (table : Object) (position : Scalar) (item : Object)
  deriving DecidableEq
inductive Members where
  | nil
  | cons (v : Object) (vs : Members)
  deriving DecidableEq
end

mutual
def Object.value (r : Input) : Object → Value
  | .arg n => r.object n
  | .source s => s.encode r
  | .item s i => (s.get r (index r i)).getD default
  | .whole s => Store.slice (s.view r)
  | .part s i n => Store.part (r.store s) (index r i) (index r n)
  | .wordPart s i n => Store.wordPart (r.store s) (index r i) (index r n)
  | .region v => .byteView (v.view r)
  | .acquired d stamp => d.build r (r.mem.owners+stamp)
  | .bits n => .word (evaluate r n)
  | .octet n => .octet (evaluate r n).toUInt8
  | .ref v => .reference (v.value r)
  | .record fs => .record (fs.values r)
  | .revised e t i v => (e.perform (t.value r) (index r i) (v.value r)).table
  | .removed e t i v => (e.perform (t.value r) (index r i) (v.value r)).item
def Members.values (r : Input) : Members → List Value
  | .nil => [] | .cons v vs => v.value r :: vs.values r
end

abbrev Object.bytePart (s : Source) (i n : Scalar) := Object.region (.range (.source s) i n)
abbrev Term := Payload Scalar Object
def octet (v : Scalar) : Term := .atom (.octet v)
def bits (v : Scalar) : Term := .word v.asNumber
def object (id : String) : Term := .atom (.arg id)
def store (s : Source) : Term := .atom (.source s)
def element (s : Source) (i : Scalar) : Term := .atom (.item s i)
def part (s : Source) (i n : Scalar) : Term := .atom (.part s i n)
abbrev tuple := @Payload.tuple Scalar Object
def base (r : Input) : Adapter.Env Scalar Object where
  scalar := evaluate r
  object := Object.value r
  memory _ := r.mem
  policy := r.policy
def value (r : Input) (t : Term) := t.value (base r)


mutual
/-- Embed a structured element when its owner moves inside another value. -/
def capture : Term → Object
  | .word n => .bits (Formula.get n)
  | .atom o => o
  | .ref v => .ref (capture v)
  | .record fs => .record (captureFields fs)
def captureFields : Adapter.Fields Scalar Object → Members
  | .nil => .nil | .cons v vs => .cons (capture v) (captureFields vs)
end

mutual
theorem captured (r : Input) : (t : Term) → (capture t).value r=value r t
  | .word n => by cases n <;> rfl
  | .atom _ => rfl
  | .ref v => congrArg Value.reference (captured r v)
  | .record fs => congrArg Value.record (capturedFields r fs)
theorem capturedFields (r : Input) : (fs : Adapter.Fields Scalar Object) →
    (captureFields fs).values r=fs.values (base r)
  | .nil => rfl
  | .cons v vs => by
    change (capture v).value r :: (captureFields vs).values r = _
    rw [captured,capturedFields]; rfl
end

namespace Mutation
structure Request where
  edit : Edit
  table : Object
  position : Scalar
  incoming : Object
  deriving DecidableEq
def Request.result (d : Request) (r : Input) := d.edit.perform (d.table.value r) (index r d.position) (d.incoming.value r)
def Request.revised (d : Request) : Term := .atom (.revised d.edit d.table d.position d.incoming)
def Request.removed (d : Request) : Term := .atom (.removed d.edit d.table d.position d.incoming)
end Mutation

end Vive.Core.Reference.Library.Collection
