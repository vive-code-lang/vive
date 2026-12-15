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
  | search (shared : Bool) | member (shared : Bool)
  deriving DecidableEq,Repr

def Query.name : Query → String
  | .find _ | .search _ => "find" | _ => "contains"

def Query.fresh (q : Query) (xs : Array α) (empty : α) :=
  match q with
  | .find f | .contains (some f) => replyArgs f xs empty
  | _ => xs.push empty

def queries (p : Checked) (proc : CheckedProc) : List Query :=
  let tagged (f : Format) := [Query.find f, .contains (some f)]
  match proc.decl.args.map (fun s => (s.ty,s.live)) with
  | [(Ty.ref (.buf .word),true),(.word,true),(.word,false)] => [.contains none]
  | [(Ty.ref (.buf .word),true),(.word,true),(.word,false),(.word,false)] => tagged .pair
  | [(Ty.ref (.buf .word),true),(.word,true),(.named name _,false)] =>
    ((Format.sum? p name).map tagged).getD []
  | [(receiver,true),(key,true),(.named name _,false)] =>
    let shared := receiver matches .ref _
    if key.intDomain? != some IntDomain.word || !(receiver matches .named .. | .ref (.named ..)) then [] else
      match (p.findRecord? name).map (·.cases) with
      | some [(_,1),(_,0),(_,0)] => [.search shared]
      | some [(_,1),(_,1)] => [.member shared]
      | _ => []
  | _ => []

def Query.handle (q : Query) (owner : α) (box borrow : α → α) :=
  match q with
  | .search shared | .member shared => if shared then borrow (box owner) else box owner
  | _ => borrow owner

def receiver (q : Query) (r : Request) := q.handle r.vec.owner (fun v => .record [v]) .reference
private def fields (q : Query) (r : Request) := #[some (receiver q r),word r.key]
def inputs (q : Query) (r : Request) := q.fresh (fields q r) none
def Query.output (q : Query) (r : Request) :=
  let hit := r.vec.found r.key
  let present := if hit then 1 else 0
  match q with
  | .find f => reply f (fields q r) hit (.word (r.vec.position r.key).toUInt64)
  | .contains (some f) => reply f (fields q r) true (.word present)
  | .contains none => (fields q r).push (word present)
  | .search _ => (fields q r).push (some (.record
      (if hit then [.word 0,.word (r.vec.position r.key).toUInt64] else [.word 1])))
  | .member _ => reply .result (fields q r) true (.word present)

def Query.call (q : Query) (r : Request) : Call :=
  ⟨inputs q r,r.mem,r.policy,r.vec.position r.key,true,q.output r,r.mem⟩

abbrev Certificate (p : Checked) (proc : CheckedProc) :=
  Selected (queries p proc) Query.call p proc

theorem Certificate.read (c : Certificate p proc) (r : Request) :
    (c.form.call r).runs p proc (c.worker.cost.bound (r.vec.position r.key)) := c.worker.executes r

end Read

end Vive.Core.Reference.Library.WordVector
