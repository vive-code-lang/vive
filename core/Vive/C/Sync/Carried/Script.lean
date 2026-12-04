-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Method

/-! A single script specifies each method’s inline vector actions and raw provider calls. The source performs each action on a typed buffer, and the generated C transmits the corresponding descriptor and whole element. Repeated raw refusals precede the accepted blocking lock. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
inductive Local
  | init (ok : Bool) | put | take | free
  deriving DecidableEq, Repr

inductive Call
  | local_ (op : Local)
  | raw (role : Role) (ok : Bool)
  deriving DecidableEq, Repr

def Call.physical (x : Values W α) : Call → Event W α
  | .local_ (.init b) => x.allocate b
  | .local_ .put => x.put
  | .local_ .take => x.take
  | .local_ .free => x.release
  | .raw r b => x.raw r b

def Role.before : Role → List Call
  | .create => [.local_ (.init true),.local_ .put]
  | .call .unlock => [.local_ .put]
  | _ => []

def Role.after_ : Role → Bool → List Call
  | .create,false | .call .close,true => [.local_ .take,.local_ .free]
  | .call (.lock _),true => [.local_ .take]
  | _,_ => []

def Role.calls (r : Role) (d : Decision) (n : Nat) :=
  if d = .exhausted then [Call.local_ (.init false)]
  else r.before ++ List.replicate n (.raw r false) ++ .raw r d.ok :: r.after_ d.ok

variable (v : Values W α)

private theorem opening (r : Role) : r.before.map (Call.physical v) = v.opening r := by
  cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

private theorem tail_ (r : Role) (b : Bool) : (r.after_ b).map (Call.physical v) = v.suffix r b := by
  cases b <;> cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

theorem physical (r : Role) (d : Decision) (n : Nat) : (r.calls d n).map (Call.physical v) = v.ops r d n := by
  unfold Role.calls Values.ops
  split <;> first | rfl | simp [opening,tail_,Call.physical]

end Vive.C.Sync.Carried
