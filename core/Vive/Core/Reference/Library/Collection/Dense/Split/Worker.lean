-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Split.Model
import Vive.Core.Reference.Library.Collection.Dense.Transfer
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! The same preflight, exact allocation and transfer justify either
    two owners on success or an owner in the returned sum. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Split
open Adapter Preflight Transfer

def tagged (format : Edit.Format) (r : Request) : Call :=
  let head := if r.ok then r.front else r.src
  ⟨Edit.replyArgs format #[owned r.src,word r.index] none,r.mem,r.policy,r.units,true,
    Edit.reply format #[owned head,word r.index] r.ok (box r.back),r.after⟩

private def plan (r : Request) : Plan := ⟨r.src,r.fresh,r.fresh,r.index,r.policy,r.mem,r.acquire.2⟩
private def label (r : Request) := Label.mk (position r.index.toNat r.src.len) r.ok
private def values (r : Sample label b) := plan r.val
private def active (b : Label) := if b.order = .gt then false else b.ok
private def memory (b : Label) := if b.order = .gt then 0 else 1

private theorem valid (r : Request) : active (label r) = r.ok ∧
    (plan r).env.memory (memory (label r)) = r.after := by
  simp only [active,memory,label,plan,Plan.env,Plan.values,Env.structured]
  by_cases bad : position r.index.toNat r.src.len = .gt
  · have invalid : ¬r.inside := Nat.not_le.mpr (past.mp bad)
    simp [bad,Request.ok,Request.after,invalid]
  · have inside : r.inside := Nat.le_of_not_gt (mt past.mpr bad)
    simp [bad,Request.after,inside]

private theorem inside (x : Sample label b) (fit : b.order ≠ .gt) : x.val.inside :=
  Nat.le_of_not_gt (fun h => fit ((congrArg Label.order x.property).symm.trans (past.mpr h)))

private def allocate (b : Label) (f : Transfer.Frame) (arg : f.number? a = some (.ref .count)) (fit : b.order ≠ .gt) :
    Adapter.Effect (Transfer.world (values (b:=b))) (.init i a) f 0 :=
  ⟨b.ok,if b.ok then f.set! i (obj .ready) else f,1,fun x => by
    have n : readArg ((values x).env.slots f) a = .ok x.val.units.toUInt64 := (values x).env.arg arg
    have granted := congrArg Label.ok x.property
    have ok : (Reference.request x.val.policy x.val.mem x.val.units).1 = b.ok := by
      simpa [label,Request.ok,Request.acquire,inside x fit] using granted
    change runOp x.val.policy ((values x).env.slots f) x.val.mem _ = _
    simp only [runOp,n,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' (bound x.val),ok]
    cases b.ok <;> simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;> rfl⟩

private def issue (b : Label) : Adapter.Reader (Transfer.world (values (b:=b))) p where
  primitive op f m := match op,m with
    | .init i a,0 =>
      if h : f.number? a = some (.ref .count) ∧ b.order ≠ .gt then some (allocate b f h.1 h.2) else none
    | op,m => structured? (fun x => (values x).values) op f m
  calculate op l r := match op,l,r with
    | .sub,.ref .len,.ref .cut =>
      if h : b.order ≠ .gt then some ⟨.ref .count,fun x => by
        change x.val.src.len.toUInt64 - x.val.index = x.val.units.toUInt64
        simpa [Request.units] using word_sub (inside x h)⟩ else none
    | _,_,_ => none

private def args := #[obj .src,reg .cut,.vacant]
private def pattern (b : Label) : Pattern Mark (Payload Mark Role) :=
  let ok := active b
  ⟨args,ok,if ok then #[obj .head,reg .cut,obj .joined] else args,memory b⟩

def paths [DecidableEq Instr] (p : Checked) : Cases spec Label Mark (Payload Mark Role) p where
  all := all
  covers := covers
  classify := label
  world _ := Transfer.world values
  pattern := pattern
  meaning b x := by
    rcases x with ⟨r,rfl⟩
    change (pattern (label r)).eval (plan r).env = spec r
    simp only [pattern,Pattern.eval,spec,(valid r).1,(valid r).2]
    cases r.ok <;> rfl
  reader b := Transfer.reader values (issue b) (.ref .cut) b (fun _ => rfl)
    (fun x => x.val.valid) (fun x => congrArg Label.order x.property)
    (by
      intro h x
      have yes : x.val.ok := (congrArg Label.ok x.property).trans h
      change x.val.inside ∧ x.val.fresh.len+x.val.tail.length ≤ x.val.fresh.cap
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1,by simp [Request.fresh,Capacity.State.len]⟩)

def tagged? [DecidableEq Instr] (format : Edit.Format) (p : Checked) (q : CheckedProc) :
    Option (Implementation (tagged format) p q) :=
  let out : Cases (tagged format) Label Mark (Payload Mark Role) p := {paths p with
    pattern b :=
      let ok := active b
      let start := #[obj .src,reg .cut]
      let finish := #[if ok then obj .head else obj .src,reg .cut]
      ⟨Edit.replyArgs format start .vacant,true,Edit.response format finish ok (.atom .joined),memory b⟩
    meaning b x := by
      rcases x with ⟨r,rfl⟩
      change Pattern.eval _ (plan r).env = tagged format r
      simp only [Pattern.eval,tagged,show (paths p).classify r=label r from rfl,(valid r).1,(valid r).2]
      simp only [Plan.env,Edit.argsEval,Edit.replyEval]
      cases r.ok <;> rfl }
  out.certify? q

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths p).certify? q

end Vive.Core.Reference.Library.Collection.Dense.Split
