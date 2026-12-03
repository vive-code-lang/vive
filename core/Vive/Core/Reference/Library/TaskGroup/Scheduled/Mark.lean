-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Replay
import Vive.Core.Reference.Library.TaskGroup.Recovery.Journal

/-! Observed synchronization points of a task dispatcher. Internal
    value operations and unsuccessful lock attempts contribute
    no mark. Claims and fills use their actual operand values. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

inductive Mark where
  | acquired (key : UInt64) (v : Value)
  | returned (key : UInt64) (v : Value)
  | retain (key : UInt64)
  | release (key : UInt64)
  | atomic (e : Cancellation.Event)
  | claim (pool : Nat) (index : UInt64) (ok : Bool)
  | fill (pool : Nat) (index : UInt64) (v : Value)
  | other

private def contents (v : Option Value) := SharedCell.payload (.word 0) v

def reported : Exchange → List Mark
  | ⟨.external name,args,ok,slots⟩ =>
    match name,args.toList with
    | "vv_shared_lock", [some (.word id_),some (.word _),none] =>
      if ok then [.acquired id_ (contents slots[2]!)] else []
    | "vv_shared_unlock", [some (.word id_),some value] =>
      if ok then [.returned id_ (contents (some value))] else []
    | "vv_shared_acquire", [some (.word id_)] => [.retain id_]
    | "vv_shared_release", [some (.word id_)] => [.release id_]
    | "vv_atomic_load", [some (.word id_),none] =>
      match slots[1]! with
      | some (.word n) => [.atomic (.load id_ n)]
      | _ => [.other]
    | "vv_atomic_store", [some (.word id_),some (.word n)] => if n == 1 then [.atomic (.set id_)] else [.other]
    | "vv_atomic_clone", [some (.word id_)] => [.atomic (.cloned id_)]
    | "vv_atomic_release", [some (.word id_)] => [.atomic (.released id_)]
    | _,_ => [.other]
  | _ => [.other]

def instruction (op : Op) (s : Slots) (out : Effect) : List Mark :=
  if Interleaving.CallTree.portable op then [] else
  match op with
  | .joinStart => []
  | .destination (.claim _ view arg) =>
    match Reference.arena s view,readArg s arg with
    | .ok pool,.ok index => [.claim pool index out.ok]
    | _,_ => [.other]
  | .destination (.fill view ticket item) =>
    match Reference.arena s view,readArg s (.reg ticket),liveAt s item with
    | .ok pool,.ok index,.ok v => [.fill pool index v]
    | _,_,_ => [.other]
  | _ => [.other]

def observe : Observe Mark where
  operation op s _ out := instruction op s out
  answer decl args _ out := match decl.nativeLeaf with
    | some (.external name) => reported ⟨.external name,args,out.ok,out.slots⟩
    | _ => [.other]

theorem quiet : Interleaving.CallTree.Quiet observe := by
  intro op slots m out h
  simp [observe,instruction,h]

abbrev run (d : Driver σ) (p) (policy) (q) (args) := Eval observe d p policy (Machine.frame q args)
abbrev port (d : Driver σ) := Interleaving.CallTree.port d observe

/-- The oracle of completed hosted replies, indexed by the selected
    native leaf and retaining its real before-and-after host state. -/
def oracle (d : Driver σ) : Provider.Oracle σ :=
  fun leaf args m h out k => ∃ decl, decl.nativeLeaf = some leaf ∧ d decl args m h = .ok (some out,k)

theorem real (t : port d (.external name) args m h out k) :
    (∃ original before raw after, oracle d (.external name) args original before raw after ∧
      out = Interleaving.CallTree.onto m raw) ∧ k = h ++ reported ⟨.external name,args,out.ok,out.slots⟩ := by
  obtain ⟨decl,orig,before,raw,after,found,reply,rfl,rfl⟩ := t
  exact ⟨⟨orig,before,raw,after,⟨decl,found,reply⟩,rfl⟩,by simp [observe,found,Interleaving.CallTree.onto]⟩

theorem publication (abi : Provider.Supplies p (oracle d) Dialogue.Published) :
    Provider.Supplies p (port d) Dialogue.Published := by
  intro n q leaf found native args m h out k t
  obtain ⟨decl,orig,before,raw,after,body,reply,rfl,_⟩ := t
  exact abi n q leaf found native args orig before raw after ⟨decl,body,reply⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
