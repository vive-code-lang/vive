-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Intern.Row.Worker

namespace Vive.Core.Reference.Library.WordMap.Intern.Row
open Adapter Collection.Dense
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

private theorem equal (y : Run (K:=K) b) :
    (y.x.next==y.x.rows.items.size.toUInt64)=b.align := by
  have rows := Nat.lt_of_le_of_lt y.x.rows.valid y.x.rows.fit
  have count := Nat.lt_of_le_of_lt y.x.paired rows
  rw [←y.align]
  apply Bool.eq_iff_iff.mpr
  simp only [Input.extend,Input.next,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' rows,UInt64.toNat_ofNat_of_lt' count]

private theorem space (y : Run (K:=K) b) (more : b.reserve) (ok : b.ok) :
    y.x.rows.items.size < y.x.room.cap := by
  have granted := (Bool.and_eq_true_iff.mp (show y.x.room.ok && y.x.write.allocation.ok from y.ok.trans ok)).1
  rw [Input.room,y.reserve,if_pos more] at granted ⊢
  exact (Insert.sufficient _ granted).1

private theorem dispose (y : Run (K:=K) b) (ok : b.ok) (kept : !b.reserve) :
    release y.x.rows.item ((world b y).memory (if b.hit then 3 else 2)) = y.x.after := by
  have found : y.x.write.found=b.hit := y.hit
  rw [Input.after,y.ok,ok,y.reserve,kept,y.prev kept]
  simp only [Bool.not_true,Bool.false_eq_true,Bool.and_true,↓reduceIte,Write.Request.after,found]
  cases b.hit
  · rfl
  · change _ = release y.x.rows.item (release (KeyForm.stored y.x.query) y.x.room.mem)
    rw [y.prev kept];rfl

private def primitive (b : Phase) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world (K:=K) b) op f m) := match op with
  | .slen .. => f.indexedLength? (.atom .cells) .count fun _ => .direct
  | .len dst i =>
    if h : f.object? i=some (.atom .rows) ∨ f.object? i=some (.atom .room) then
      some ⟨true,f.set! dst (reg .length),m,fun y => by
        rcases h with h | h <;>
          simp only [runOp,readLength,(world b y).held h,Env.put,bind,Except.bind,pure,Except.pure] <;>rfl⟩
    else none
  | .put i j =>
    if h : b.reserve ∧ b.ok ∧ f.object? i=some (.atom .room) ∧ f.object? j=some (.atom .item) then
      some ⟨true,(f.set! j .vacant).set! i (atom .filled),m,fun y => by
        let e := world b y
        have store : liveAt (e.slots f) i=.ok (.buffer y.x.room.cap y.x.rows.items) := e.held h.2.2.1
        have item : liveAt (e.slots f) j=.ok y.x.rows.item := e.held h.2.2.2
        change runOp _ (e.slots f) _ _=_
        rw [put_at store item,if_pos (space y h.1 h.2.1),Env.put,Env.put];rfl⟩
    else none
  | .drop i =>
    if h : f.object? i=some (.atom .query) ∧ m=0 then
      some ⟨true,f.set! i .vacant,3,fun y => by
        simp only [runOp,(world b y).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else if h : f.object? i=some (.atom .item) ∧ m=(if b.hit then 3 else 2) ∧ b.ok ∧ !b.reserve then
      some ⟨true,f.set! i .vacant,4,fun y => by
        have live : liveAt ((world b y).slots f) i=.ok y.x.rows.item := (world b y).held h.1
        simp only [runOp,live,h.2.1,Env.put,bind,Except.bind,pure,Except.pure,dispose y h.2.2.1 h.2.2.2];rfl⟩
    else structured? env (.drop i) f m
  | op => structured? env op f m

variable [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr]
private def reader (p : Checked) (b : Phase) : Reader (world (K:=K) b) p where
  primitive := primitive b
  worker := worker p b
  compare f a c := match f,a,c with
    | .eq,.ref .count,.ref .length => some ⟨b.align,fun y => equal y⟩
    | _,_,_ => none

def paths (p : Checked) : Family (Input.spec (K:=K)) Phase Mark Data p :=
  ⟨Phase.all,Phase.covers,Run,fun _ y => y.x,Run.covers,world,pattern,fun _ y => meaning y,reader p⟩

def certify? (p : Checked) := (paths (K:=K) p).certify?

end Vive.Core.Reference.Library.WordMap.Intern.Row
