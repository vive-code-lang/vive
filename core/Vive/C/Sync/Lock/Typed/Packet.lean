-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Message
import Vive.C.Sync.Lock.Typed.Sample
import Vive.C.Sync.Shared.Operands

/-! Translate a logical mutex packet to its actual value arguments and staged reply. Input and output buffers have capacity one and contain the indicated word. The provider declaration, header roles and types are resolved at the call inside the selected typed graph. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}

abbrev FieldRequest := Segments.Request Term Obj

namespace Packet

def op : Packet W → Shared.Op
  | .create .. => .create | .lock .. => .lock | .unlock .. => .unlock | .release _ => .release | .close .. => .close

def ok : Packet W → Bool
  | .create _ k | .lock _ _ k | .close _ k => k.isSome
  | _ => true

def fields (word buf : W → α) (vacant : α) (out : Bool) : Packet W → Array α
  | .create v k => if out && k.isSome then #[vacant,k.elim vacant word] else #[buf v,vacant]
  | .lock k w v => #[word k,word w,if out then v.elim vacant buf else vacant]
  | .unlock k v => #[word k,if out then vacant else buf v]
  | .release k => #[word k]
  | .close k v => #[word k,if out then v.elim vacant buf else vacant]

def frame (q : Packet Term) (out : Bool) := q.fields field (item ∘ some) .vacant out
def question (q : Packet Term) : FieldRequest := ⟨q.op.symbol,q.frame false,q.ok,q.frame true⟩
def slots (q : Packet UInt64) (out : Bool) := q.fields (some ∘ Value.word) (some ∘ content ∘ some) none out

private theorem nil_ : (env x).value .vacant = none := rfl

theorem mapped (q : Packet Term) (mode : Bool) : (env x).slots (q.frame mode) = (q.map x.eval).slots mode := by
  cases mode <;> cases q
  all_goals try (rename_i opt; guard_hyp opt : Option Term; cases opt)
  all_goals simp [fields,frame,slots,Packet.map,Env.slots,Function.comp_def,Option.elim,word,buffer,nil_]

theorem op_map (q : Packet Term) : (q.map x.eval).op = q.op := by cases q <;> rfl
theorem ok_map (q : Packet Term) : (q.map x.eval).ok = q.ok := by cases q <;> simp [map,ok]

def request (args : Shared.External) : Packet UInt64 → Shared.Request Value
  | .create v _ => .create (content (some v)) args.key args.initialized
  | .lock k w _ => .lock k args.actor w args.denied
  | .unlock k v => .unlock k args.actor (content (some v))
  | .release k => .release k
  | .close k _ => .close k args.observed

def answer : Packet UInt64 → Shared.Reply Value
  | .create _ id_ => id_.elim .refused .id
  | .lock _ _ w | .close _ w => w.elim .refused (fun v => .value (content (some v)))
  | _ => .ack

theorem decode (pkt : Packet UInt64) : Shared.decode params pkt.op (pkt.slots false) = some (pkt.request params) := by
  cases pkt <;> rfl

theorem result (pkt : Packet UInt64) : (pkt.request params).effect mem pkt.answer = some ⟨pkt.ok,pkt.slots true,mem⟩ := by
  cases pkt <;> first | rfl | (rename_i out; cases out <;> rfl)

end Packet

end Vive.C.Sync.Lock.Typed
