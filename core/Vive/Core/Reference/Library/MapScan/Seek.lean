-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Symbols

namespace Vive.Core.Reference.Library.MapScan
open Adapter

inductive Case where | outside | miss | found deriving DecidableEq
def cases : List Case := [.outside,.miss,.found]
theorem covers (k : Case) : k∈cases := by cases k <;> decide
def claim (x : Request) : Case → Prop
  | .outside => x.t.width≤x.start.toNat ∧ x.pos=x.t.width
  | .miss => x.start.toNat<x.t.width ∧ x.pos=x.t.width
  | .found => x.start.toNat<x.t.width ∧ x.pos<x.t.width ∧ x.hit=some x.pair
abbrev Input k := {x // claim x k}
theorem complete (x : Request) : ∃ k, ∃ y : Input k, y.val=x := by
  rcases x.first.1 with end_ | ⟨lo,hi,live⟩
  · by_cases h : x.start.toNat<x.t.width
    · exact ⟨.miss,⟨x,h,end_⟩,rfl⟩
    · exact ⟨.outside,⟨x,Nat.le_of_not_gt h,end_⟩,rfl⟩
  · have found : x.hit=some x.pair := by cases e:x.hit <;> simp_all [Request.pair]
    exact ⟨.found,⟨x,Nat.lt_of_le_of_lt lo hi,hi,found⟩,rfl⟩

def env (k) (x : Input k) := values x.val x.val.group #[]
abbrev world (k) := World.structured (env k)
def args : Frame := #[table,reg .start,.vacant,.vacant]
def pat : Case → Pattern Mark Part
  | .outside => ⟨args,false,args,0⟩
  | .miss => ⟨args,false,#[table,reg .pos,.vacant,.vacant],0⟩
  | .found => ⟨args,true,#[table,reg .next,view (.atom .key),view (.atom .value)],0⟩
theorem meaning (k) (x : Input k) : (pat k).eval (world k x) = spec x.val := by
  cases k
  · have empty := x.val.miss x.property.2
    have stop : x.val.stop.toUInt64=x.val.start := by
      simp only [Request.stop,empty,Nat.max_eq_left x.property.1]
      exact UInt64.ofNat_toNat
    unfold spec;rw [stop,empty];rfl
  · have empty := x.val.miss x.property.2
    have stop : x.val.stop=x.val.pos := by
      simp [Request.stop,empty,Nat.max_eq_right (Nat.le_of_lt x.property.1),x.property.2]
    unfold spec;rw [stop,empty];rfl
  · have hit := x.property.2.2
    have stop : x.val.stop=x.val.pos+1 := by unfold Request.stop;rw [hit];rfl
    unfold spec;rw [stop,hit];rfl

private theorem source (x : Input k) (f : Frame) (h : f.object? i=some (.ref (.atom .row))) :
    liveAt ((world k x).slots f) i=.ok (.reference x.val.t.row) :=
  (world k x).held h
private def lend (f : Frame) (m j i a)
    (s : f.object? i=some (.ref (.atom .row))) (addr : f.number? a=some (.ref .pos)) :
    Adapter.Effect (world .found) (.borrowCell j i a) f m :=
  ⟨true,f.set! j bucket,m,fun x => by
    let e := world .found x
    have src : liveAt (e.slots f) i=.ok (.reference x.val.t.row) := source x f s
    have idx : readArg (e.slots f) a=.ok x.val.pos.toUInt64 := e.arg addr
    have hit : x.val.hit.isSome := by rw [x.property.2.2];rfl
    dsimp only;rw [x.val.borrow hit src idx,Env.put];rfl⟩
private def primitive (k : Case) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world k) op f m) :=
  match k,op with
  | k, .scap n i =>
    if h : f.object? i=some (.ref (.atom .row)) then
      some ⟨true,f.set! n (reg .cap),m,fun x => by
        dsimp only;rw [x.val.t.capacity (source x f h),Env.put];rfl⟩
    else none
  | k, .sfind n i a b =>
    if h : f.object? i=some (.ref (.atom .row)) ∧ f.number? a=some (.ref .start) ∧
          f.number? b=some (.ref .cap) then
      some ⟨true,f.set! n (reg .pos),m,fun x => by
        have lo : readArg ((world k x).slots f) a=.ok x.val.start := (world k x).arg h.2.1
        have hi : readArg ((world k x).slots f) b=.ok x.val.t.width.toUInt64 := (world k x).arg h.2.2
        simp only [runOp,readIndexed,source x f h.1,Table.row,lo,hi,Table.width_word,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .found, .borrowCell j i a =>
    if h : f.object? i=some (.ref (.atom .row)) ∧ f.number? a=some (.ref .pos)
      then some (lend f m j i a h.1 h.2) else none
  | k, other => structured? (env k) other f m

private theorem inside (x : Input k) : IR.Cmp.lt.eval x.val.start x.val.t.width.toUInt64=(k != .outside) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,Table.width_word]
  cases k
  · exact decide_eq_false (Nat.not_lt_of_le x.property.1)
  · exact decide_eq_true x.property.1
  · exact decide_eq_true x.property.1
private theorem located (x : Input k) : IR.Cmp.lt.eval x.val.pos.toUInt64 x.val.t.width.toUInt64=(k == .found) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,Table.width_word,Request.index_word]
  cases k
  · rw [x.property.2]; exact decide_eq_false (Nat.lt_irrefl _)
  · rw [x.property.2]; exact decide_eq_false (Nat.lt_irrefl _)
  · exact decide_eq_true x.property.2.1
private def reader (p : Checked) (k : Case) : Reader (world k) p where
  primitive := primitive k
  compare op a v := match op,a,v with
    | .lt,.ref .start,.ref .cap => some ⟨k != .outside,inside⟩
    | .lt,.ref .pos,.ref .cap => some ⟨k == .found,located⟩
    | _,_,_ => none
  calculate op a v := match op,a,v with
    | .add,.ref .pos,.lit n => if h : n=1 then some ⟨.ref .next,fun _ => by subst n;exact (UInt64.ofNat_add ..).symm⟩ else none
    | _,_,_ => none

def paths (p : Checked) : Family spec Case Mark Part p :=
  ⟨cases,covers,Input,fun _ x => x.val,complete,world,pat,meaning,reader p⟩
def certify? (p : Checked) (q : CheckedProc) := (paths p).certify? q
end Vive.Core.Reference.Library.MapScan
