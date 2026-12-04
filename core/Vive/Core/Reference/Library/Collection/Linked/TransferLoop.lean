-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.TransferOne

/-! The selected transfer loop counts remaining moves down to zero.
    The reservation bound is preserved after each move, giving
    a linear instruction bound in the number of transferred items. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Transfer
open Machine
def loopCode (name : String) : List Instr :=
  [.step (.set 4 (.reg 2)) 1 1,.step (.cmp .eq (.reg 4) (.lit 0)) 5 2,
   .step (.call name [] [0,1,3] []) 3 6,.step (.bin .sub 4 (.reg 4) (.lit 1)) 4 4,.jump 1,.ret true,.ret false]
structure Kernel (p : Checked) (q : CheckedProc) where
  move : Worker p (Once p)
  body : Body q (loopCode move.name) 1
def kernel? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let w ← Worker.find? p q 2 (once? p)
  return ⟨w,(←body? q (loopCode w.name) 1).down⟩
namespace Kernel
variable (c : Kernel p q)
def rate := c.move.cert.cost+4
def bound (n : Nat) := 2+c.rate*n
def cost := Adapter.Cost.mk 3 c.rate
private def f (x : Pair) (b : Bool) (total : Nat) (index : Option Value) :=
  #[src x,dst x,word total.toUInt64,word (bit b),index]
def at_ (x : Pair) (b : Bool) (total n : Nat) := f x b total (word n.toUInt64)
private theorem nonzero {x : Pair} (h : x.fits (n+1)) : (n+1).toUInt64≠0 := by
  have fit := h.1
  have len := x.src.capacity_le
  have cap := x.src.managed.capacity
  have size : n+1<2^64 := by unfold limit at cap; omega
  intro v
  have e := congrArg UInt64.toNat v
  rw [UInt64.toNat_ofNat_of_lt' size] at e; contradiction
private theorem check {x : Pair} (h : x.fits (n+1)) :
    runOp policy (at_ x b total (n+1)) m (.cmp .eq (.reg 4) (.lit 0))=.ok ⟨false,at_ x b total (n+1),m⟩ := by
  change Except.ok (Reference.Effect.mk ((n+1).toUInt64==0) _ _)=_
  rw [beq_eq_false_iff_ne.mpr (nonzero h)]
private theorem decrements (x : Pair) (n : Nat) :
    runOp policy (at_ x b total (n+1)) m (.bin .sub 4 (.reg 4) (.lit 1))=.ok ⟨true,at_ x b total n,m⟩ := by
  change Except.ok (Reference.Effect.mk true (f _ _ _ (word ((n+1).toUInt64-1))) _)=_
  have eq : (n+1).toUInt64-1=n.toUInt64 := by simp
  rw [eq]; rfl
private theorem stop (c : Kernel p q) (x : Pair) (b : Bool) (total : Nat) :
    Returns p x.src.policy 2 ⟨q,1,at_ x b total 0⟩ x.src.mem true (args x b total) x.src.mem := by
  let slots := at_ x b total 0
  have ready : Returns p x.src.policy 1 ⟨q,5,slots⟩ x.src.mem true (args x b total) x.src.mem :=
    ⟨slots,ret (c.body.site 5),rfl⟩
  exact ready.before (Library.step (ok:=true) (c.body.site 1) rfl)
private theorem step_ (x : Pair) (b : Bool) (total n : Nat) (h : x.fits (n+1))
    (rem : Returns p x.src.policy fuel ⟨q,1,at_ (x.move b) b total n⟩ x.src.mem true out x.src.mem) :
    Returns p x.src.policy (fuel+c.rate) ⟨q,1,at_ x b total (n+1)⟩ x.src.mem true out x.src.mem := by
  let y := x.move b
  have dec : Returns p x.src.policy (fuel+2) ⟨q,3,at_ y b total (n+1)⟩ x.src.mem true out x.src.mem :=
    rem.before ((Library.step (n:=fuel+1) (c.body.site 3) (decrements y n)).trans (Library.jump (c.body.site 4)))
  let k := c.move.cert.cost+1+(fuel+2)
  have enter : Returns p x.src.policy k ⟨q,2,at_ x b total (n+1)⟩ x.src.mem true out x.src.mem :=
    c.move.call (types:=[]) (args:=[0,1,3]) (c.body.site 2) rfl (c.move.cert.moves b h) (by simp [one]) rfl dec
  have cmp := Library.step (p:=p) (policy:=x.src.policy) (mem:=x.src.mem) (n:=k) (c.body.site 1) (check (total:=total) (b:=b) h)
  rw [show fuel+c.rate=k+1 by unfold k rate; omega]
  exact enter.before cmp
theorem loop (c : Kernel p q) (x : Pair) (b : Bool) (total n : Nat) (h : x.fits n) :
    Returns p x.src.policy (c.bound n) ⟨q,1,at_ x b total n⟩ x.src.mem true (args (x.step b n) b total) x.src.mem := by
  induction n generalizing x with
  | zero => exact stop c x b total
  | succ n ih =>
    have s := ih (x.move b) (Pair.accepts h)
    have next := step_ c x b total n h s
    rw [show c.bound (n+1)=c.bound n+c.rate by simp [bound,Nat.mul_add,Nat.add_assoc]]
    exact next
theorem runs (c : Kernel p q) (x : Pair) (b : Bool) (n : Nat) (h : x.fits n) :
    Returns p x.src.policy (c.cost.bound n) (Machine.frame q (args x b n)) x.src.mem true (args (x.step b n) b n) x.src.mem := by
  have done := c.loop x b n n h
  rw [show c.cost.bound n=c.bound n+1 by unfold cost bound Adapter.Cost.bound; dsimp; omega,Machine.frame,entry_vacant_locals c.body.vacant]
  exact done.before (Library.step (ok:=true) (c.body.site 0) rfl)
end Kernel
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let c ← kernel? p q
  return ⟨c.cost,fun x => c.runs x.pair x.reverse x.n x.ready⟩
end Transfer
end Linked

end Vive.Core.Reference.Library.Collection
