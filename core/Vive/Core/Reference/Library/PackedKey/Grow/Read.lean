-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Grow.Model

namespace Vive.Core.Reference.Library.PackedKey.Grow
open Machine

private def code (size : String) : List Instr :=
  [.step (.unpack 0 [2,3]) 1 1,.step (.cmp .lt (.reg 3) (.reg 1)) 2 5,
   .step (.call size [] [1,4] []) 3 7,.step (.reserve 2 (.reg 4)) 4 7,
   .step (.set 3 (.reg 1)) 5 5,.step (.pack 0 [2,3]) 6 6,.ret true,
   .step (.pack 0 [2,3]) 8 8,.ret false]

private def row (x : Request) (k : Key) (size : UInt64) (n : Option Value := none) :=
  #[none,word x.n,some k.data.owner,word size,n]
private def count (x : Request) := word x.groups.toUInt64
private def at_ (x : Request) (b : Bool) := row x (if b then x.larger else x.key) x.key.size (count x)

private theorem reserve (x : Request) :
    runOp x.policy (at_ x false) x.mem (.reserve 2 (.reg 4))=
      .ok ⟨x.plan.1,at_ x x.plan.1,x.plan.2⟩ := by
  have live : liveAt (at_ x false) 2=.ok x.key.data.owner := rfl
  have len : readArg (at_ x false) (.reg 4)=.ok x.groups.toUInt64 := rfl
  simp only [runOp,live,OwnerKey.Key.owner,Value.growth,len,bind,Except.bind,pure,Except.pure,
    UInt64.toNat_ofNat_of_lt' x.fit]
  unfold Request.plan Request.width
  by_cases h : x.groups≤x.key.data.cells.size
  · simp only [h,↓reduceIte]
    have e : x.larger.data.owner=x.key.data.owner :=
      congrArg (Value.owner x.key.data.id) (x.keep h)
    simp only [at_,row,Bool.false_eq_true,↓reduceIte,e]
  · simp only [h,↓reduceIte]
    cases (Reference.request x.policy x.mem (x.groups-x.key.data.cells.size)).1 <;>rfl

variable {q : CheckedProc} {p : Checked} (x : Request)
  (a : Worker p (fun w => PLift (Body w Extent.code 3))) (c : Body q (code a.name) 3)
include c

private theorem finish (b : Bool) (k : Key) (n : Option Value) :
    Returns p x.policy 2 ⟨q,if b then 5 else 7,row x k k.size n⟩ m b (x.args k) m := by
  let f := #[some (ContentKey.stored k),word x.n,none,none,n]
  cases b
  · exact ⟨f,(step (ok:=true) (c.site 7) rfl).trans (ret (c.site 8)),rfl⟩
  · exact ⟨f,(step (ok:=true) (c.site 5) rfl).trans (ret (c.site 6)),rfl⟩

private theorem grows :
    Returns p x.policy 4 ⟨q,3,at_ x false⟩ x.mem x.plan.1
      (x.args (if x.plan.1 then x.larger else x.key)) x.plan.2 := by
  have rest : Returns p x.policy 3 ⟨q,if x.plan.1 then 4 else 7,at_ x x.plan.1⟩ x.plan.2
      x.plan.1 (x.args (if x.plan.1 then x.larger else x.key)) x.plan.2 := by
    cases x.plan.1
    · exact (finish x a c false x.key (count x)).extend (by decide)
    · exact (finish x a c true x.larger (count x)).before (step (ok:=true) (no:=5) (c.site 4) rfl)
  exact rest.before (step (c.site 3) (reserve x))

private theorem edits : x.spec.runs p q 12 := by
  let start := row x x.key x.key.size
  have sub := Extent.rounded (p:=p) (pol:=x.policy) (m:=x.mem) a.cert.down x.n.toNat x.n.toNat_lt
  unfold Extent.args at sub
  rw [show x.n.toNat.toUInt64=x.n from UInt64.ofNat_toNat] at sub
  have rest : Returns p x.policy 10 ⟨q,if x.longer then 2 else 5,start⟩ x.mem
      x.reply.1 (x.args x.result) x.reply.2 := by
    unfold Request.reply Request.result
    cases x.longer
    · exact (finish x a c true x.key none).extend (by decide)
    · exact a.call (s:=start) (c.site 2) rfl sub (Nat.le_refl _) rfl (grows x a c)
  let f := x.args x.key ++ Array.replicate 3 none
  have open_ : runOp x.policy f x.mem (.unpack 0 [2,3])=.ok ⟨true,start,x.mem⟩ := rfl
  have test : runOp x.policy start x.mem (.cmp .lt (.reg 3) (.reg 1))=.ok ⟨x.longer,start,x.mem⟩ := by
    have h : IR.Cmp.lt.eval x.key.size x.n=x.longer := by simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,Request.longer]
    rw [←h];rfl
  unfold Adapter.Call.runs
  rw [frame,entry_vacant_locals c.vacant]
  exact rest.before ((step (c.site 0) open_).trans (step (c.site 1) test))

omit c in
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation Request.spec p q) := do
  let a ← Worker.find? p q 2 (fun w => body? w Extent.code 3)
  let c ← body? q (code a.name) 3
  return ⟨⟨12,0⟩,fun x => edits x a c.down⟩
end Vive.Core.Reference.Library.PackedKey.Grow
