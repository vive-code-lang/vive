-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Adapter.Cases

/-! A keyed word query retains the receiver and key while reporting
    its answer as a tag and payload. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Read
open Adapter

inductive Query where
  | get | find | contains
  deriving DecidableEq,Repr

def Query.all : List Query := [.get,.find,.contains]

def Query.name : Query → String
  | .get => "get" | .find => "find" | .contains => "contains"

def Query.answer (r : Request) : Query → Option UInt64
  | .get => r.vec.items[r.a.toNat]?
  | .find => if r.vec.found r.a then some (r.vec.position r.a).toUInt64 else none
  | .contains => some (if r.vec.found r.a then 1 else 0)

private def fields (r : Request) (tag payload : Option Value) : Slots := #[some r.vec.view,word r.a,tag,payload]

def inputs (r : Request) := fields r none none
def Query.output (q : Query) (r : Request) :=
  fields r (word (if (q.answer r).isSome then 0 else 1)) (word ((q.answer r).getD 0))

def Query.call (q : Query) (r : Request) : Call :=
  ⟨inputs r,r.mem,r.policy,r.vec.position r.a,true,q.output r,r.mem⟩

structure Certificate (p : Checked) (proc : CheckedProc) (q : Query) where
  shape : Shape proc true 1
  worker : Implementation q.call p proc

theorem Certificate.read (c : Certificate p proc q) (r : Request) :
    Returns p r.policy (c.worker.cost.bound (r.vec.position r.a)) (Machine.frame proc (inputs r)) r.mem
      true (q.output r) r.mem := c.worker.executes r

end Read

end Vive.Core.Reference.Library.WordVector
