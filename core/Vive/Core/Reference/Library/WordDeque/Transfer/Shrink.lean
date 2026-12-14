-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Transfer.Append
import Vive.Core.Reference.Library.WordDeque.Transfer.ShrinkPlan
import Vive.Core.Reference.Library.WordDeque.Transfer.Storage
import Vive.Core.Reference.Library.WordDeque.Init.Worker

/-! Check the selected ring reads, allocation, transfer and empty release.
    A successful initialization leaves room for the entire donor, so
    append cannot grow and the two cleanup loops never need to retry. -/
namespace Vive.Core.Reference.Library.WordDeque.Transfer.Shrink
open Vive.Core Reference Library WordDeque
open scoped Loop

private def code (cap len init append release : String) : List Instr :=
  [.step (.borrow 2 0 ⟨false,[]⟩) 1 1,
   .step (.call cap [] [2,3] []) 2 2,
   .step (.call len [] [2,5] []) 15 15,
   .step (.select .lt 4 (.reg 5) (.reg 1) (.reg 1) (.reg 5)) 4 4,
   .step (.cmp .eq (.reg 3) (.lit 0)) 7 5,
   .step (.bin .shr 6 (.reg 3) (.lit 1)) 6 6,
   .step (.cmp .lt (.reg 6) (.reg 4)) 7 8,
   .ret true,
   .step (.call init [] [7,4] []) 9 11,
   .step (.call append [] [7,0] []) 12 10,
   .step (.call release [] [7] []) 11 10,
   .ret false,
   .step (.call release [] [0] []) 13 12,
   .step (.move 7 0) 14 14,
   .ret true,
   .step (.endLoans [2]) 3 3]

structure Kernel (p : Checked) (q : CheckedProc) where
  capacity : Library.Worker p (Adapter.Implementation (Metric.spec true) p)
  length : Library.Worker p (Adapter.Implementation (Metric.spec false) p)
  init : Library.Worker p (Init.Round.Certificate p)
  append : Library.Worker p (Adapter.Implementation Append.spec p)
  release : Library.Worker p (Adapter.Implementation Empty.spec p)
  body : Body q (code capacity.name length.name init.name append.name release.name) 6

variable (g : Kernel p q) (r : Request Value)
local notation "orig" => some r.deq.owner
local notation "half" => (r.deq.cap / 2)
local notation "mem" => Init.Request.final (init r)
local notation "freed" => Empty.freed (old r)
def frame (owner fresh : Option Value) : Slots :=
  #[owner,word r.a,none,word r.deq.cap.toUInt64,word (target r).toUInt64,
    word r.deq.len.toUInt64,word (Nat.toUInt64 half),fresh]

include g in
private theorem publish (item : Value) :
    Returns p r.policy 2 ⟨q,13,frame r none (some item)⟩ freed true #[some item,word r.a] freed := by
  let out := frame r (some item) none
  have move : runOp r.policy (frame r none (some item)) freed (.move 7 0)=.ok ⟨true,out,freed⟩ := rfl
  exact ⟨out,(step (g.body.site 13) move).trans (ret (g.body.site 14)),rfl⟩

include g in
private theorem release (item : Value) :
    Returns p r.policy (g.release.cert.cost.bound 0+3) ⟨q,12,frame r (some (old r).deq.owner) (some item)⟩
      mem true #[some item,word r.a] freed := by
  let f := frame r (some (old r).deq.owner) (some item)
  have sub := g.release.cert.executes (old r)
  rw [Empty.spec,if_pos (show (old r).deq.len=0 from rfl)] at sub
  exact g.release.call (s:=f) (g.body.site 12) rfl sub (Nat.le_refl _) (by restoreDeque) (publish g r item)

def transferCost := g.append.cert.cost.bound r.deq.len + 1 + (g.release.cert.cost.bound 0 + 3)

include g in
private theorem transfer (h : (init r).result=some d) :
    Returns p r.policy (transferCost g r) ⟨q,9,frame r orig (some d.owner)⟩
      mem true #[some (ring r d).owner,word r.a] freed := by
  let f := frame r orig (some d.owner)
  let a := app r h
  have sub := g.append.cert.executes a
  change Returns p r.policy _ (Machine.frame _ a.args) mem a.space.ok a.output a.space.mem at sub
  unfold Append.output at sub
  rw [enough r h,joined r h] at sub
  have send : ([7,0].map fun i => f[i]!).toArray=a.args := by
    unfold f; rw [←fresh_owner r h]; rfl
  exact g.append.call (s:=f) (g.body.site 9) send sub (Nat.le_refl _) (by restoreDeque)
    (release g r (ring r d).owner)

def answer : Slots := #[some (result r).deq.owner,word r.a]
local notation "new" => Init.Request.result (init r)

include g in
private theorem created (yes : active r) :
    Returns p r.policy (transferCost g r)
      ⟨q,if (new).isSome then 9 else 11,frame r orig ((new).map Ring.owner)⟩ mem
      (result r).ok (answer r) (result r).mem := by
  unfold answer
  rw [result,if_pos yes]
  cases h : new
  · let f := frame r orig none
    have refused : Returns p r.policy 1 ⟨q,11,f⟩ mem false (args r) mem :=
      ⟨f,ret (g.body.site 11),rfl⟩
    exact refused.extend (by unfold transferCost;omega)
  · exact transfer g r h

def allocationCost := g.init.cert.proof.rate*65 + 1 + transferCost g r
include g in
private theorem allocate (yes : active r) :
    Returns p r.policy (allocationCost g r) ⟨q,8,frame r orig none⟩
      r.mem (result r).ok (answer r) (result r).mem := by
  let f := frame r orig none
  have sub := g.init.cert.creates (init r)
  exact g.init.call (s:=f) (g.body.site 8) rfl sub (Nat.le_refl _) (by restoreDeque) (created g r yes)

include g in
private theorem keep (no : ¬active r) (s : Slots) (pref : Prefix (args r) s) :
    Returns p r.policy 1 ⟨q,7,s⟩ r.mem (result r).ok (answer r) (result r).mem := by
  unfold answer; rw [result,if_neg no]
  exact ⟨s,ret (g.body.site 7),pref⟩

private theorem half_lt : half < 2^64 := by have h:=r.valid.word; omega

include g in
private theorem floorTest (nz : r.deq.cap ≠ 0) :
    Returns p r.policy (allocationCost g r+1) ⟨q,6,frame r orig none⟩
      r.mem (result r).ok (answer r) (result r).mem := by
  let f := frame r orig none
  have test : runOp r.policy f r.mem (.cmp .lt (.reg 6) (.reg 4)) =
      .ok ⟨decide (half < target r),f,r.mem⟩ := by
    change Except.ok (Effect.mk (IR.Cmp.lt.eval (Nat.toUInt64 half) (target r).toUInt64) _ _)=_
    rw [cmp_lt (half_lt r) (representable r)]
  by_cases high : half < target r
  · rw [decide_eq_true high] at test
    have no : ¬active r := by unfold active; omega
    have stop := (keep g r no f rfl).extend (show 1≤allocationCost g r by unfold allocationCost;omega)
    exact stop.before (step (g.body.site 6) test)
  · rw [decide_eq_false high] at test
    exact (allocate g r ⟨nz,by omega⟩).before (step (g.body.site 6) test)

def initial (loan cap aim len : Option Value) : Slots :=
  #[orig,word r.a,loan,cap,aim,len,none,none]
local notation "width" => word r.deq.cap.toUInt64
local notation "len" => word r.deq.len.toUInt64
local notation "aim" => word (Nat.toUInt64 (target r))
local notation "ready" => initial r none width aim len

include g in
private theorem capacityTest :
    Returns p r.policy (allocationCost g r+3) ⟨q,4,ready⟩
      r.mem (result r).ok (answer r) (result r).mem := by
  have cmp : IR.Cmp.eq.eval r.deq.cap.toUInt64 0 = decide (r.deq.cap=0) := by
    apply Bool.eq_iff_iff.mpr
    simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' r.valid.word]
  have test : runOp r.policy ready r.mem (.cmp .eq (.reg 3) (.lit 0)) =
      .ok ⟨decide (r.deq.cap=0),ready,r.mem⟩ := by rw [←cmp]; rfl
  by_cases z : r.deq.cap=0
  · rw [decide_eq_true z] at test
    exact ((keep g r (by simp [active,z]) ready rfl).extend (show 1≤allocationCost g r+2 by omega)).before
      (step (g.body.site 4) test)
  · rw [decide_eq_false z] at test
    have half_ : IR.Bin.shr.eval r.deq.cap.toUInt64 1=(Nat.toUInt64 half) := by
      apply UInt64.toNat_inj.mp
      simp [IR.Bin.eval,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,
         UInt64.toNat_ofNat_of_lt' r.valid.word,UInt64.toNat_ofNat_of_lt' (half_lt r)]
    have calc_ : runOp r.policy ready r.mem (.bin .shr 6 (.reg 3) (.lit 1)) =
        .ok ⟨true,frame r orig none,r.mem⟩ := by unfold frame;rw [←half_];rfl
    exact (floorTest g r z).before ((step (g.body.site 4) test).trans (step (g.body.site 5) calc_))

local notation "view" => some r.deq.view

include g in
private theorem choose :
    Returns p r.policy (allocationCost g r+5) ⟨q,15,initial r view width none len⟩
      r.mem (result r).ok (answer r) (result r).mem := by
  let f := initial r none width none len
  have drop : runOp r.policy (initial r view width none len) r.mem (.endLoans [2]) =
      .ok ⟨true,f,r.mem⟩ := rfl
  have lt : IR.Cmp.lt.eval r.deq.len.toUInt64 r.a = decide (r.deq.len < r.a.toNat) := by
    simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' r.valid.length]
  have select_ : runOp r.policy f r.mem (.select .lt 4 (.reg 5) (.reg 1) (.reg 1) (.reg 5)) =
      .ok ⟨true,ready,r.mem⟩ := by
    change (do
      let w ← readArg f (if IR.Cmp.lt.eval r.deq.len.toUInt64 r.a then .reg 1 else .reg 5)
      pure (Effect.mk true (f.set! 4 (word w)) r.mem))=_
    rw [lt]
    by_cases high : r.deq.len < r.a.toNat
    · have eq : (target r).toUInt64 = r.a := by
        rw [target,Nat.max_eq_right (Nat.le_of_lt high)]; simp
      rw [decide_eq_true high,eq]; rfl
    · have eq : target r = r.deq.len := Nat.max_eq_left (Nat.le_of_not_gt high)
      rw [decide_eq_false high,eq];rfl
  exact (capacityTest g r).before ((step (g.body.site 15) drop).trans (step (g.body.site 3) select_))

def cost : Adapter.Cost :=
  ⟨g.capacity.cert.cost.fixed + g.length.cert.cost.fixed + g.init.cert.proof.rate*65 +
    g.append.cert.cost.fixed + g.release.cert.cost.fixed + 13, g.append.cert.cost.rate⟩

include g in
theorem executes : (spec r).runs p q ((cost g).bound (spec r).units) := by
  let first := args r ++ Array.replicate 6 none
  let a := initial r view none none none
  let b := initial r view width none none
  have borrow : runOp r.policy first r.mem (.borrow 2 0 ⟨false,[]⟩) = .ok ⟨true,a,r.mem⟩ := rfl
  have getLen := g.length.call (s:=b) (g.body.site 2) rfl
    (g.length.cert.executes r) (Nat.le_refl _) (by restoreDeque) (choose g r)
  have getCap := g.capacity.call (s:=a) (g.body.site 1) rfl
    (g.capacity.cert.executes r) (Nat.le_refl _) (by restoreDeque) getLen
  change Returns p r.policy _ (Machine.frame q (args r)) r.mem (result r).ok (answer r) (result r).mem
  rw [Machine.frame,entry_vacant_locals g.body.vacant]
  have fuel : (cost g).bound (spec r).units =
      g.capacity.cert.cost.bound 0+1+(g.length.cert.cost.bound 0+1+(allocationCost g r+5))+1 := by
    simp only [spec,cost,allocationCost,transferCost,Adapter.Cost.bound];omega
  rw [fuel];exact getCap.before (step (g.body.site 0) borrow)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let cap ← Library.Worker.find? p q 1 (Metric.read? true p)
  let size ← Library.Worker.find? p q 2 (Metric.read? false p)
  let init ← Library.Worker.find? p q 8 (Init.Round.certify? p)
  let append ← Library.Worker.find? p q 9 (Append.read? p)
  let release ← Library.Worker.find? p q 12 (Empty.read? p)
  let body ← body? q (code cap.name size.name init.name append.name release.name) 6
  let g := Kernel.mk cap size init append release body.down
  return ⟨cost g,executes g⟩

namespace Fit
private def code (shrink : String) : List Instr :=
  [.step (.set 1 (.lit 0)) 1 1,.step (.call shrink [] [0,1] []) 2 3,.ret true,.ret false]
variable (w : Library.Worker p (Adapter.Implementation spec p))
private def cost : Adapter.Cost := {w.cert.cost with fixed:=w.cert.cost.fixed+3}

private theorem executes (b : Body q (code w.name) 1) (r : Request Value) :
    (fitSpec r).runs p q ((cost w).bound (fitSpec r).units) := by
  let x := {r with a:=0}
  let res := result x
  let out : Slots := #[some res.deq.owner]
  have stop : Returns p r.policy 1 ⟨q,if res.ok then 2 else 3,answer x⟩ res.mem res.ok out res.mem := by
    cases res.ok
    · exact ⟨_,ret (b.site 3),rfl⟩
    · exact ⟨_,ret (b.site 2),rfl⟩
  have set_ : runOp r.policy #[some r.deq.owner,none] r.mem (.set 1 (.lit 0))=.ok ⟨true,args x,r.mem⟩ := rfl
  have called := w.call (s:=args x) (b.site 1) rfl (w.cert.executes x) (Nat.le_refl _) (by restoreDeque) stop
  change Returns p r.policy _ (Machine.frame q #[some r.deq.owner]) r.mem res.ok out res.mem
  rw [Machine.frame,entry_vacant_locals b.vacant]
  have fuel : (cost w).bound (fitSpec r).units=w.cert.cost.bound r.deq.len+3 := by
    simp only [fitSpec,cost,Adapter.Cost.bound];omega
  rw [fuel]; exact called.before (step (b.site 0) set_)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation fitSpec p q) := do
  let shrink ← Library.Worker.find? p q 1 (Shrink.read? p)
  return ⟨cost shrink,executes shrink (←body? q (code shrink.name) 1).down⟩
end Fit
end Vive.Core.Reference.Library.WordDeque.Transfer.Shrink
