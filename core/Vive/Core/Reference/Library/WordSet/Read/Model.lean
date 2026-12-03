-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Erase
import Vive.Core.Reference.Library.WordSet.Find.Reader

/-! The word-set facade reports physical count and capacity,
    membership, destructive lookup and disposal. An absent key
    on a destructive lookup leaves the same owner in place. -/
namespace Vive.Core.Reference.Library.WordSet.Read

open Adapter
inductive Query where | len | capacity | contains | remove | take | release
  deriving DecidableEq
def Query.all : List Query := [.len,.capacity,.contains,.remove,.take,.release]
def Query.name : Query → String
  | .len => "len" | .capacity => "capacity" | .contains => "contains"
  | .remove => "remove" | .take => "take_item" | .release => "release"
def Query.keyed : Query → Bool | .contains | .take | .remove => true | _ => false
def Query.shared : Query → Bool | .len | .capacity => true | _ => false
def Query.erases : Query → Bool | .remove | .take => true | _ => false
def Query.after (q : Query) (x : Request) := if q.erases then erase x.t x.key else x.t
def flag (b : Bool) : UInt64 := if b then 1 else 0
def Query.result (q : Query) (x : Request) : UInt64 := match q with
  | .len => x.t.len.toUInt64 | .capacity => x.t.cap.toUInt64 | .contains => flag x.has
  | .take => if x.has then x.key else 0 | _ => 0
def Query.tag (q : Query) (x : Request) := flag (q.erases && !x.has)
def Query.final (q : Query) (x : Request) := if q=.release then x.t.dispose x.mem else x.mem
def Query.value (q : Query) (t : Table) := some (if q.shared then Value.reference t.owner else t.owner)
def Query.args (q : Query) (x : Request) :=
  if q.keyed then #[q.value x.t,word x.key,none,none] else #[q.value x.t,none,none]
def Query.out (q : Query) (x : Request) :=
  let t := if q=.release then none else q.value (q.after x)
  let tag := word (q.tag x)
  let r := word (q.result x)
  if q.keyed then #[t,word x.key,tag,r] else #[t,tag,r]
def Query.spec (q : Query) (x : Request) : Call := ⟨q.args x,x.mem,x.policy,x.t.top,true,q.out x,q.final x⟩

abbrev Input := Sample Request.has
def idx (x : Request) := x.index.getD 0
def found_ (x : Input true) : x.val.index = some (idx x.val) := by
  have h := x.val.present.trans x.property
  unfold idx; cases e : x.val.index
  · simp [e] at h
  · rfl
theorem absent (x : Input false) : x.val.index=none := by
  have h := x.val.present.trans x.property
  cases e : x.val.index
  · rfl
  · simp [e] at h
def predWord (x : Request) := (x.position.offset x.t.cap).toUInt64
def rawFrame (x : Request) (p i : Option Value) :=
  #[some x.t.row.storage,some x.t.dir.owner,word (mask x.t.cap),word x.key,word (hash x.key),p,i]
def rawSpec (x : Request) : Call :=
  ⟨rawFrame x none none,x.mem,x.policy,x.t.top,x.has,rawFrame x (word (predWord x)) (Find.argIndex x.index),x.mem⟩

end Vive.Core.Reference.Library.WordSet.Read
