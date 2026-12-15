-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Projection
import Vive.Core.CopyBytes.Access
import Vive.Core.Reference.Interleaving.Bridge.Arms

/-! Instructions whose decision and result slots depend only on the
    current frame. Byte stores also issue a write to the shared store.
    Their decision depends on the logical window and stored value. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference

export Vive.Core.Reference.Interleaving.Bridge.Arms (plain)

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
    if i + layout.bytes ≤ v.length ∧ b ≤ layout.maxValue ∧ v.external then some ⟨v,i,b,layout⟩ else none
  | _ => none

def Thread.write (f : Thread) : Option Field := do
  let .step op .. ← f.frame.proc.code[f.frame.pc]? | none
  record f.frame.slots op

def apply (m : Memory) (e : Option Field) := e.elim m (·.apply m)

def primitive (op : Op) := plain op || (op matches .byteStore .. | .object (.reborrow ..))

private theorem plain_record (pure_ : plain op) : record slots op = none := by cases op <;> first | contradiction | rfl

private theorem store (ran : runOp policy slots m (.byteStore dst i x layout) = .ok out) (n : Memory) :
    runOp policy slots n (.byteStore dst i x layout) =
      .ok {out with mem := apply n (record slots (.byteStore dst i x layout))} := by
  obtain ⟨v,addr,word,view,idx,val,_⟩ := RepeatedStores.store_frame ran
  rw [RepeatedStores.checked_store view idx val] at ran ⊢
  cases ran
  simp only [record,view,idx,val,Except.toOption,bind,Option.bind,decide_eq_true_eq]
  split <;> rfl

theorem transport (ok : primitive op) (ran : runOp policy slots m op = .ok out) (n : Memory) :
    runOp policy slots n op = .ok {out with mem := apply n (record slots op)} := by
  rcases Bool.or_eq_true_iff.mp ok with ok | field
  · have varies := independent (policy := policy) (slots := slots) ok n m
    simp only [ran,Except.map] at varies
    rw [plain_record ok]
    exact varies
  · cases op <;> try contradiction
    case byteStore => exact store ran n
    case object op =>
      cases op <;> try contradiction
      case reborrow dst src =>
        have local_ : LocalEffect (fun m => runOp policy slots m (.object (.reborrow dst src))) := by
          simp only [runOp,objectOp]
          exact next fun _ => localOk _ _
        have varies := local_ n m
        simp only [ran,Except.map] at varies
        exact varies

end ViveProofs.Concurrency.Confluence
