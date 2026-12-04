-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Machine

/-! Equality of the projected token registry determines the physical atomic table. For an initially unlocked shared table, equality of its bank and counts determines the whole physical shared table. This recovers the original allocation identities, payloads, counts and lock ownership at a completed task-group client. -/
namespace Vive.C.Sync.Runtime

open Core.Reference.Library.TaskGroup (Store)
open Core.Reference.Library.Cancellation (Token)

theorem word_eq {h k : Atomic.Heap} (l : Atomic.Live h) (r : Atomic.Live k)
    (eq : Atomic.registry h = Atomic.registry k) : h = k := by
  funext i
  have count := (Atomic.registry_count l i).symm.trans (eq ▸ Atomic.registry_count r i)
  have item := congrFun eq i
  cases a : h i <;> cases b : k i <;> simp [Atomic.registry,a,b] at item <;> try rfl
  rename_i x y
  simp [a,b] at count
  have val : x.value = y.value := congrArg Token.bits item
  cases x; cases y
  simp_all [Atomic.Cell.mk.injEq,UInt64.toNat_inj]

def Idle (s : State) := ∀ i c, s.heap i = some c → c.owner = none
def Idle.empty : Idle State.empty := fun _ _ e => by cases e

theorem shared_eq_of {h k : State} (idle : Idle h)
    (bank : Shared.bank ty id h.heap = Shared.bank ty id k.heap) (counts : Shared.shares h.heap = Shared.shares k.heap) :
    h.heap = k.heap := by
  funext i
  have payload := congrFun bank i
  have count := congrFun counts i
  cases a : h.heap i <;> cases b : k.heap i
  case none.none => rfl
  case none.some x =>
    simp [Shared.bank,Shared.entry,a,b] at payload
    split at payload <;> cases payload
  case some.none x => simp [Shared.bank,Shared.entry,a,b,idle _ _ a] at payload
  case some.some x y =>
    have sx := idle _ _ a
    simp [Shared.bank,Shared.entry,a,b,sx] at payload
    by_cases sy : y.owner = none <;> simp [sy] at payload
    simp [Shared.shares,Shared.counted,a,b] at count
    cases x; cases y
    simp_all [Shared.Cell.mk.injEq,UInt64.toNat_inj]

def Restored (before after_ : State) := after_.heap = before.heap ∧ after_.words = before.words

theorem restored (idle : Idle h) (ret : load ty k = load ty h) : Restored h k :=
  ⟨(shared_eq_of idle (congrArg Store.bank ret.symm) (congrArg Store.shares ret.symm)).symm,
    word_eq k.live h.live (congrArg Store.tokens ret)⟩

end Vive.C.Sync.Runtime
