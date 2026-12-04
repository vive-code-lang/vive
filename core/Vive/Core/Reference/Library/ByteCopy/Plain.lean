-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Loop

/-! The plain buffer allocates its exact length once. Refusal
    exits with the allocation receipt and the original argument. -/
namespace Vive.Core.Reference.Library.ByteCopy

namespace Plain
def mode (zero : Bool) := if zero then Mode.zero else Mode.buffer
variable {r : Request} {zero : Bool} {q : CheckedProc} {p : Checked}
local notation "after" => (mem (mode zero) r)
def ready (zero : Bool) (r : Request) (dst : Option Value) : Slots :=
  let n := word r.count
  if zero then #[n,dst,none,none,none,none,n] else #[Bytes.view r.view,dst,none,n,none,none,none]
def blank (zero : Bool) (r : Request) := some ((mode zero).prefix_ r 0)
def amount (zero : Bool) : Arg := .reg (if zero then 0 else 3)
def load (zero : Bool) : Op := if zero then .set 6 (.reg 0) else .len 3 0
def start (zero : Bool) (r : Request) := #[some ((mode zero).arg r),none,none,none,none,none,none]
def count (zero : Bool) : Op := if zero then .set 3 (.reg 0) else .len 4 0
def measured (zero : Bool) (r : Request) :=
  let n := word r.count
  let out := blank zero r
  if zero then #[n,out,none,n,none,none,n] else #[Bytes.view r.view,out,none,n,n,none,none]

private theorem opened : runOp r.policy (start zero r) r.mem (load zero)=.ok ⟨true,ready zero r none,r.mem⟩ := by cases zero <;> rfl
private theorem allocated (reply : ((mode zero).result r).1=ok) :
    runOp r.policy (ready zero r none) r.mem (.init 1 (amount zero))=
      .ok ⟨ok,ready zero r (if ok then blank zero r else none),after⟩ := by
  have val : readArg (ready zero r none) (amount zero)=.ok r.count := by cases zero <;> rfl
  have e : Reference.request r.policy r.mem r.len=(ok,mem (mode zero) r) := by rw [←reply]; cases zero <;> rfl
  simp only [runOp,val,r.size,e,bind,Except.bind,pure,Except.pure]
  cases ok <;> cases zero <;> rfl
private theorem measured_ : runOp r.policy (ready zero r (blank zero r)) after (count zero)=
    .ok ⟨true,measured zero r,after⟩ := by cases zero <;> rfl
private theorem initial : runOp r.policy (measured zero r) after (.set (mode zero).counter (.lit 0))=
    .ok ⟨true,(mode zero).header r 0 none,after⟩ := by cases zero <;> rfl

variable (body : Shape q (mode zero))
include body
private theorem prepared (reply : ((mode zero).result r).1=ok) :
    Machine.exec p r.policy (n+2) (Machine.frame q (args (mode zero) r none)) [] r.mem=
      run p r.policy q after n (if ok then 2 else 4) (ready zero r (if ok then blank zero r else none)) := by
  rw [Machine.frame,entry_vacant_locals body.vacant]
  have eq : (mode zero).slots=5 := by cases zero <;> rfl
  rw [eq]
  have x : q.code[0]?=some (.step (load zero) 1 1) := by cases zero <;> exact body.site 0
  have y : q.code[1]?=some (.step (.init 1 (amount zero)) 2 4) := by cases zero <;> exact body.site 1
  exact (step x opened).trans (step y (allocated reply))
private theorem middle : run p r.policy q after (n+3) 2 (ready zero r (blank zero r))=
    Machine.exec p r.policy n (started (mode zero) r q 0 none) [] after := by
  have x : q.code[2]?=some (.jump 5) := by cases zero <;> exact body.site 2
  have y : q.code[5]?=some (.step (count zero) 6 6) := by cases zero <;> exact body.site 5
  have z : q.code[6]?=some (.step (.set (mode zero).counter (.lit 0)) (mode zero).enter (mode zero).enter) := by cases zero <;> exact body.site 6
  exact (jump x).trans ((step y measured_).trans (step z initial))
private theorem refused : Returns p r.policy 1 ⟨q,4,ready zero r none⟩ after false (args (mode zero) r none) after := by
  cases zero <;> exact ⟨_,ret (body.site 4),rfl⟩
def build : Adapter.Implementation (spec (mode zero)) p q where
  cost := ⟨8,6⟩
  executes r := by
    change Returns _ _ (8+6*r.len) _ _ ((mode zero).result r).1 (args (mode zero) r (if ((mode zero).result r).1 then some ((mode zero).out r) else none)) (mem (mode zero) r)
    cases reply : ((mode zero).result r).1
    · exact ((refused body).before (prepared body reply)).extend (by omega)
    · have done := loop (p:=p) (r:=r) (i:=0) (last:=none) body r.len (Nat.zero_add _)
      have successful := done.before ((prepared body reply).trans (middle body))
      have price : (mode zero).price=6 := by cases zero <;> rfl
      exact successful.extend (by rw [price]; omega)
omit body
def read? [DecidableEq Instr] (zero : Bool) (p : Checked) (q : CheckedProc) :=
  (body? q (code "" (mode zero)) (mode zero).slots).map fun body => build (zero:=zero) (p:=p) body.down
end Plain

end Vive.Core.Reference.Library.ByteCopy
