-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Adapter.Parameters

/-! A keyed word query retains the receiver and key while reporting
    its answer as a tag and payload. -/
namespace Vive.Core.Reference.Library.WordVector

structure Request extends Receiver where
  key : UInt64

namespace Read
open Adapter

abbrev Shape (p : CheckedProc) := p.decl.args.map (fun s => (s.ty,s.live)) = formals (.ref (.buf .word)) 1

inductive Query where
  | find | contains
  deriving DecidableEq,Repr

def Query.all : List Query := [.find,.contains]

def Query.name : Query → String
  | .find => "find" | .contains => "contains"

def Query.answer (r : Request) : Query → Option UInt64
  | .find => if r.vec.found r.key then some (r.vec.position r.key).toUInt64 else none
  | .contains => some (if r.vec.found r.key then 1 else 0)

private def fields (r : Request) (tag payload : Option Value) : Slots := #[some r.vec.view,word r.key,tag,payload]

def inputs (r : Request) := fields r none none
def Query.output (q : Query) (r : Request) :=
  fields r (word (if (q.answer r).isSome then 0 else 1)) (word ((q.answer r).getD 0))

def Query.call (q : Query) (r : Request) : Call :=
  ⟨inputs r,r.mem,r.policy,r.vec.position r.key,true,q.output r,r.mem⟩

structure Certificate (p : Checked) (proc : CheckedProc) (q : Query) where
  shape : Shape proc
  worker : Implementation q.call p proc

theorem Certificate.read (c : Certificate p proc q) (r : Request) :
    Returns p r.policy (c.worker.cost.bound (r.vec.position r.key)) (Machine.frame proc (inputs r)) r.mem
      true (q.output r) r.mem := c.worker.executes r

end Read

end Vive.Core.Reference.Library.WordVector
