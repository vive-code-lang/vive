-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Workers.Execute

/-! Read the physical words as their source values, restoring each nominal resource constructor. The raw storage of a consumed handle is outside the logical exit frame. The observed input slots and returned slots are the public slots of the source method. -/
namespace Vive.C.Sync.Workers

open Callback.Workers (Mode)
open Core.Reference
open Core.Reference.Library
open Core.Reference.Library.Cancellation (Operation)


def observe (slots : Values) (params : List Mode) : Core.Reference.Slots :=
  (slots.zipWith (fun v mode => v.word?.bind fun w => match mode.shape with
    | .record .. => Atomic.Public.pack w
    | .box .. => Core.Reference.Library.Cancellation.packed w
    | _ => some (.word w)) params).toArray

def input (r : Role) (ns : Names) (x y z : UInt64) := observe (frame r x y z none false) (signature r ns)

def returned (r : Role) (ns : Names) (out : Callback.Workers.Return UInt64 Views.Descriptor) : Machine.Stop :=
  let values := if r.primitive = .release then #[none] else observe out.slots (signature r ns)
  match out.status with
  | .success => .returned true values
  | .failure => .returned false values
  | .fault => .fault "unexpected exceptional result"

def result_ (r : Role) (ns : Names) (x y z : UInt64) (v : Atomic.Reply) :=
  returned r ns (expected r x y z v).returned

theorem atomicInput (op : Atomic.Op) : input (.atomic op) ns x y z = Atomic.Public.args ((Role.atomic op).request x y z alloc) := by
  cases op <;> rfl

theorem tokenInput (op : Operation) : input (.token op) ns x y z = op.arguments x := by cases op <;> rfl

theorem atomicResult (op : Atomic.Op) :
    result_ (.atomic op) ns x y z v = .returned v.ok (Atomic.Public.final_ v ((Role.atomic op).request x y z alloc)) := by
  cases v with | mk ok out => cases op <;> cases ok <;> cases out <;> rfl

theorem tokenResult {op : Operation} (reply : Cancel.Receipt x op v event stop) :
    result_ (.token op) ns x y z v = stop := by
  cases reply <;> try rfl
  case check n =>
    change returned _ _ ⟨.ofBool (n == 0),_⟩ = _
    cases n == 0 <;> rfl

theorem width (op : Atomic.Op) :
    (signature (.atomic op) ns).length = (Atomic.Public.final_ r ((Role.atomic op).request x y z a)).size := by
  cases op <;> rfl

theorem replays (n : q.decl.args.length = out.size) (ran : Transfer.Replays d p policy q args m h ok out last) :
    Dialogue.Replays d p policy q args m h (.returned ok out) m last := by
  obtain ⟨vals,see,fuel,ran⟩ := ran
  have pick : Dialogue.visible q.decl.args.length (.returned ok vals) = .returned ok out := by
    change Machine.Stop.returned ok (vals.toList.take q.decl.args.length).toArray = _
    rw [n,show vals.toList.take out.size = out.toList from see,Array.toArray_toList]
  refine ⟨fuel,fun i fit => ?_⟩
  have ret := ran i fit
  cases eq : d.run p policy i (Machine.frame q args) [] m h with
  | error => rw [eq] at ret; cases ret
  | ok result =>
    rw [eq] at ret
    have flag : result.val = (.returned ok vals,m,last) := Except.ok.inj ret
    change Except.ok (Dialogue.visible _ result.val.1,result.val.2) = _
    rw [flag,pick]

end Vive.C.Sync.Workers
