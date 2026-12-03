-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Adapter.Cases

/-! The public read operations on a valid vector. The physical result is
    a tag and payload, with the input reference and any scalar retained. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Read
open Adapter

inductive Query where
  | len | capacity | isEmpty | get | find | contains
  deriving DecidableEq,Repr

def Query.all : List Query := [.len,.capacity,.isEmpty,.get,.find,.contains]

def Query.name : Query → String
  | .len => "len" | .capacity => "capacity" | .isEmpty => "is_empty"
  | .get => "get" | .find => "find" | .contains => "contains"

def Query.keyed : Query → Bool | .get | .find | .contains => true | _ => false

def Query.answer (r : Request) : Query → Option UInt64
  | .len => some r.vec.len.toUInt64
  | .capacity => some r.vec.cap.toUInt64
  | .isEmpty => some (if r.vec.len = 0 then 1 else 0)
  | .get => r.vec.items[r.a.toNat]?
  | .find => if r.vec.found r.a then some (r.vec.position r.a).toUInt64 else none
  | .contains => some (if r.vec.found r.a then 1 else 0)

def Query.fields (q : Query) (r : Request) (tag payload : Option Value) : Slots :=
  if q.keyed then #[some r.vec.view,word r.a,tag,payload] else #[some r.vec.view,tag,payload]

def Query.args (q : Query) (r : Request) := q.fields r none none
def Query.output (q : Query) (r : Request) :=
  q.fields r (word (if (q.answer r).isSome then 0 else 1)) (word ((q.answer r).getD 0))

def Query.call (q : Query) (r : Request) : Call :=
  ⟨q.args r,r.mem,r.policy,r.vec.position r.a,true,q.output r,r.mem⟩

structure Certificate (p : Checked) (proc : CheckedProc) (q : Query) where
  shape : Shape proc true (if q.keyed then 1 else 0)
  worker : Implementation q.call p proc

theorem Certificate.read (c : Certificate p proc q) (r : Request) :
    Returns p r.policy (c.worker.cost.bound (r.vec.position r.a)) (Machine.frame proc (q.args r)) r.mem
      true (q.output r) r.mem := c.worker.executes r

end Read

end Vive.Core.Reference.Library.WordVector
