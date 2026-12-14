-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Call
import Vive.Core.Reference.Library.Adapter.Cases

/-! A valid pair borrows two residents. Refusal of either lookup releases
    any loan already opened and leaves the result vacant. -/
namespace Vive.Core.Reference.Library.VectorCompare
open Machine

def code (compare : String) : List Instr :=
  [.step (.borrowCell 4 0 (.reg 1)) 1 5,.step (.borrowCell 5 0 (.reg 2)) 2 6,
   .step (.set 3 (.lit 1)) 3 3,.step (.call compare [] [4,5,3] []) 7 7,
   .ret true,.ret false,.step (.endLoans [4]) 5 5,.step (.endLoans [4,5]) 4 4]

structure Input where
  values : Array Value
  cap : Nat
  a : UInt64
  b : UInt64
  mem : Memory
  policy : RunPolicy

def pair (x y : Value) (v : UInt64) : Slots :=
  #[some (.reference x),some (.reference y),word v]

namespace Input
def source (i : Input) := Value.reference (.buffer i.cap i.values)
def args (i : Input) (result : Option Value := none) : Slots := #[some i.source,word i.a,word i.b,result]
def response (i : Input) (reply : Option UInt64) : Adapter.Call :=
  ⟨i.args,i.mem,i.policy,0,reply.isSome,i.args (reply.map Value.word),i.mem⟩

def compared (i : Input) (p : Checked) (q : CheckedProc) (reply : Option UInt64) (fuel : Nat) : Prop :=
  match i.values[i.a.toNat]?,i.values[i.b.toNat]? with
  | some x,some y => ∃ n,reply = some n ∧ Returns p i.policy fuel (frame q (pair x y 1)) i.mem true (pair x y n) i.mem
  | _,_ => reply = none

private def slots (i : Input) (x y : Option Value := none) (v : Option UInt64 := none) :=
  i.args (v.map Value.word) ++ #[x.map Value.reference,y.map Value.reference]

private theorem borrow (i : Input) (v : UInt64) (number : readArg s key = .ok v)
    (source_ : liveAt s 0 = .ok i.source) :
    runOp i.policy s i.mem (.borrowCell dst 0 key) = .ok (match i.values[v.toNat]? with
      | none => ⟨false,s,i.mem⟩
      | some x => ⟨true,s.set! dst (some (.reference x)),i.mem⟩) := by
  simp only [runOp,number,source_,source,bind,Except.bind,pure,Except.pure]
  cases i.values[v.toNat]? <;> rfl

theorem executes (i : Input) (w : Worker p rule) (h : Body q (code w.name) 2)
    (test : i.compared p w.proc reply fuel) : (i.response reply).runs p q (fuel+6) := by
  change Returns p i.policy _ (frame q i.args) i.mem reply.isSome (i.args (reply.map Value.word)) i.mem
  rw [frame,entry_vacant_locals h.vacant]
  let s := i.slots
  have end_ : Returns p i.policy 1 ⟨q,5,s⟩ i.mem false i.args i.mem := ⟨s,ret (h.site 5),rfl⟩
  have first := i.borrow (s:=s) (dst:=4) (key:=.reg 1) i.a rfl rfl
  unfold compared at test
  cases left : i.values[i.a.toNat]? with
  | none =>
    rw [left] at first test
    subst reply
    exact (end_.before (step (h.site 0) first)).extend (by omega)
  | some x =>
    rw [left] at first test
    let u := i.slots (some x)
    have second := i.borrow (s:=u) (dst:=5) (key:=.reg 2) i.b rfl rfl
    cases right : i.values[i.b.toNat]? with
    | none =>
      rw [right] at second test
      subst reply
      have clear : runOp i.policy u i.mem (.endLoans [4]) = .ok ⟨true,s,i.mem⟩ := rfl
      have back := (end_.before (step (h.site 6) clear)).before (step (h.site 1) second)
      exact (back.before (step (h.site 0) first)).extend (by omega)
    | some y =>
      rw [right] at second test
      obtain ⟨n,rfl,cmp⟩ := test
      let v := i.slots (some x) (some y)
      let ready := i.slots (some x) (some y) (some 1)
      let answered := i.slots (some x) (some y) (some n)
      let out := i.slots none none (some n)
      have set_ : runOp i.policy v i.mem (.set 3 (.lit 1)) = .ok ⟨true,ready,i.mem⟩ := rfl
      have clear : runOp i.policy answered i.mem (.endLoans [4,5]) = .ok ⟨true,out,i.mem⟩ := rfl
      have done_ : Returns p i.policy 2 ⟨q,7,answered⟩ i.mem true (i.args (word n)) i.mem :=
        ⟨out,(step (h.site 7) clear).trans (ret (h.site 4)),rfl⟩
      have call_ := w.call (s:=ready) (h.site 3) rfl cmp (Nat.le_refl 3) rfl done_
      exact ((call_.before (step (h.site 2) set_)).before (step (h.site 1) second)).before (step (h.site 0) first)
end Input
end Vive.Core.Reference.Library.VectorCompare
