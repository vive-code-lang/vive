-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! A keyed word query retains the receiver and key while reporting
    the first matching index or its presence. -/
namespace Vive.Core.Reference.Library.WordVector

structure Request extends Receiver where
  key : UInt64

namespace Read
open Adapter Collection.Dense.Edit

inductive Query where
  | find (f : Format)
  | contains (f : Option Format)
  deriving DecidableEq,Repr

def Query.name : Query → String
  | .find _ => "find" | .contains _ => "contains"

def Query.fresh (q : Query) (xs : Array α) (empty : α) :=
  match q with
  | .find f | .contains (some f) => replyArgs f xs empty
  | .contains none => xs.push empty

def queries (p : Checked) (proc : CheckedProc) : List Query :=
  let tagged (f : Format) := [Query.find f, .contains (some f)]
  match proc.decl.args.map (fun s => (s.ty,s.live)) with
  | [(Ty.ref (.buf .word),true),(.word,true),(.word,false)] => [.contains none]
  | [(Ty.ref (.buf .word),true),(.word,true),(.word,false),(.word,false)] => tagged .pair
  | [(Ty.ref (.buf .word),true),(.word,true),(.named name _,false)] =>
    ((Format.sum? p name).map tagged).getD []
  | _ => []

private def fields (r : Request) := #[some r.vec.view,word r.key]
def inputs (q : Query) (r : Request) := q.fresh (fields r) none
def Query.output (q : Query) (r : Request) :=
  let hit := r.vec.found r.key
  let present := if hit then 1 else 0
  match q with
  | .find f => reply f (fields r) hit (.word (r.vec.position r.key).toUInt64)
  | .contains (some f) => reply f (fields r) true (.word present)
  | .contains none => (fields r).push (word present)

def Query.call (q : Query) (r : Request) : Call :=
  ⟨inputs q r,r.mem,r.policy,r.vec.position r.key,true,q.output r,r.mem⟩

structure Certificate (p : Checked) (proc : CheckedProc) where
  query : Query
  shape : query ∈ queries p proc
  worker : Implementation query.call p proc

theorem Certificate.read (c : Certificate p proc) (r : Request) :
    (c.query.call r).runs p proc (c.worker.cost.bound (r.vec.position r.key)) := c.worker.executes r

end Read

end Vive.Core.Reference.Library.WordVector
