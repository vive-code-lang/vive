-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Projection
import Vive.Core.RepeatedStoreBounds

/-! Instructions whose decision and result slots depend only on the
    current frame. Byte stores also issue a write to the shared store.
    Their decision depends on the logical window and stored value. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference

def plain : Op → Bool
  | .boolEq .. | .scalar .. | .set .. | .countZeros .. | .bin .. | .divmod .. | .cmp .. | .lookup .. | .select ..
  | .move .. | .inject .. | .caseOf .. | .openWindow .. | .pack .. | .unpack .. | .store .. | .load ..
  | .octetLoad .. | .octetFind .. | .openSpan .. | .openSlice .. | .borrow .. | .borrowCell .. | .clear ..
  | .endLoans .. | .len .. | .capacity ..
  | .compactOpen .. | .compactClose .. | .compactNext .. | .compactNextBack .. | .compactKeep .. | .compactLast ..
  | .put .. | .take .. | .exchange .. | .swap .. | .reverseRange .. | .copyWithin .. | .extendWithin ..
  | .copyFromSlice .. | .appendSlice .. | .sfind .. | .smask .. | .scap .. | .slen .. | .shas .. | .sput ..
  | .exchangeField .. | .stake .. | .srotate .. | .smoveWithin .. | .smove .. => true
  | _ => false

private def LocalEffect (f : Memory → Result Effect) :=
  ∀ m n, f m = (f n).map fun result => {result with mem := m}

private theorem localOk (b : Bool) (s : Slots) : LocalEffect fun m => .ok ⟨b,s,m⟩ := fun _ _ => rfl

private theorem localError (msg : String) : LocalEffect fun _ => .error msg := fun _ _ => rfl

private theorem next {read : Result α} {k : α → Memory → Result Effect} (go : ∀ x, LocalEffect (k x)) :
    LocalEffect (fun m => read >>= fun x => k x m) := by
  cases read with
  | error _ => exact localError _
  | ok x => exact go x

private theorem independent {op : Op} (pure_ : plain op) : LocalEffect (fun m => runOp policy slots m op) := by
  cases op <;> try contradiction
  all_goals simp only [runOp]
  all_goals repeat' first | exact localOk _ _ | exact localError _ | apply next; intro x | split

structure Field where
  view : ByteView
  index : Nat
  value : UInt64
  layout : ByteLayout

def Field.apply (x : Field) (m : Memory) :=
  RepeatedStores.writeField x.view m x.index x.value x.layout

def record (s : Slots) : Op → Option Field
  | .byteStore dst pos word layout => do
    let v ← (readByteView s dst).toOption
    let i := (← (readArg s pos).toOption).toNat
    let b ← (readArg s word).toOption
    if i + layout.bytes > v.length || b > layout.maxValue then none else some ⟨v,i,b,layout⟩
  | _ => none

def Thread.write (f : Thread) : Option Field := do
  let .step op .. ← f.frame.proc.code[f.frame.pc]? | none
  record f.frame.slots op

def apply (m : Memory) (e : Option Field) := e.elim m (·.apply m)

def primitive (op : Op) := plain op || (op matches .byteStore ..)

private theorem plain_record (pure_ : plain op) : record slots op = none := by cases op <;> first | contradiction | rfl

private theorem store (ran : runOp policy slots m (.byteStore dst i x layout) = .ok out) (n : Memory) :
    runOp policy slots n (.byteStore dst i x layout) =
      .ok {out with mem := apply n (record slots (.byteStore dst i x layout))} := by
  obtain ⟨v,view,next⟩ := Result.bind_ok ran
  obtain ⟨addr,idx,next⟩ := Result.bind_ok next
  obtain ⟨word,val,_⟩ := Result.bind_ok next
  by_cases h : addr.toNat + layout.bytes > v.length || word > layout.maxValue
  · simp only [runOp,view,idx,val,bind,Except.bind,h,if_true,pure,Except.pure] at ran ⊢
    cases ran
    simp only [record,view,idx,val,Except.toOption,bind,Option.bind,h,if_true]
    rfl
  · have room : addr.toNat + layout.bytes ≤ v.length := by
      have no : ¬addr.toNat + layout.bytes > v.length := fun g => h (by simp [g])
      omega
    have fits : word ≤ layout.maxValue := UInt64.not_lt.mp (fun g => h (by simp [g]))
    rw [RepeatedStores.run_store_field view idx val room fits] at ran ⊢
    cases ran
    simp only [record,view,idx,val,Except.toOption,bind,Option.bind,if_neg h]
    rfl

theorem transport (ok : primitive op) (ran : runOp policy slots m op = .ok out) (n : Memory) :
    runOp policy slots n op = .ok {out with mem := apply n (record slots op)} := by
  rcases Bool.or_eq_true_iff.mp ok with ok | field
  · have varies := independent (policy := policy) (slots := slots) ok n m
    simp only [ran,Except.map] at varies
    rw [plain_record ok]
    exact varies
  · cases op <;> try contradiction
    exact store ran n

end ViveProofs.Concurrency.Confluence
