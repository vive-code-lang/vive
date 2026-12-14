-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Mutable

/-! The selected mutable step transfers its first occupied bucket.
    The caller receives the value and a ticket holding the original key. -/
namespace Vive.Core.Reference.Library.MapScan.Mutable
open Adapter
inductive Mark where | mask | width | start | pos | left | rest | hash deriving DecidableEq
inductive Data where | row | hole | key | item deriving DecidableEq
private abbrev Part := Payload Mark Data
private abbrev Frame := Structured Mark Data
private def num (m : Mark) : Part := .word (.ref m)
private def state (hole : Bool) : Part :=
  if hole then .tuple [.atom .hole,num .mask,num .pos,num .rest]
  else .tuple [.atom .row,num .mask,num .start,num .left]
private def bucket : Part := .tuple [num .hash,.atom .key,.atom .item]
private def visit : Part := .tuple [.tuple [state true,num .hash,.atom .key]]
private def live (x : Cursor) := x.hit.isSome
private abbrev Input := Sample live
private def env (b) (v : Input b) : Env Mark Data :=
  let x := v.val
  {scalar
    | .mask => x.t.mask | .width => x.t.width.toUInt64 | .start => x.at_ | .pos => x.pos.toUInt64
    | .left => x.remaining.toUInt64 | .rest => x.advance.remaining.toUInt64 | .hash => x.pair.hash
   object
    | .row => x.t.row | .hole => (x.t.put x.pos none).row | .key => x.pair.key | .item => x.pair.value
   policy := x.policy,memory _ := x.mem}
private abbrev world b := World.structured (env b)
private def pat (b : Bool) : Pattern Mark Part :=
  let args := #[(Payload.tuple [state false]).symbol,.vacant,.vacant]
  ⟨args,b,if b then #[.vacant,visit.symbol,.object (.atom .item)] else args,0⟩
private theorem meaning (b) (v : Input b) : (pat b).eval (world b v)=spec v.val := by
  have hit : v.val.hit.isSome=b := v.property
  unfold spec;rw [hit];cases b <;> rfl

private def primitive (b : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match b,op with
  | true,.sfind j i a w =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .start) ∧ f.number? w=some (.ref .width) then
      some ⟨true,f.set! j (.word (.ref .pos)),m,fun v => by
        let x := v.val
        have row : liveAt ((world true v).slots f) i=.ok x.t.row := (world true v).held h.1
        have lo : readArg ((world true v).slots f) a=.ok x.at_ := (world true v).arg h.2.1
        have hi : readArg ((world true v).slots f) w=.ok x.t.width.toUInt64 := (world true v).arg h.2.2
        rw [Cursor.active v.property] at lo
        simp only [runOp,readIndexed,row,Table.row,lo,hi,Table.width_word,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | true,.stake i a j =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .pos) then
      some ⟨true,(f.set! i (.object (.atom .hole))).set! j bucket.symbol,m,fun v => by
        let x := v.val
        have row : liveAt ((world true v).slots f) i=.ok x.t.row := (world true v).held h.1
        have k : readArg ((world true v).slots f) a=.ok x.pos.toUInt64 := (world true v).arg h.2
        have slot : x.t.item x.pos=some x.pair := x.entry v.property
        have at_ : x.t.cells[x.pos]?.join=some x.pair.bucket := by rw [Table.at,slot];rfl
        simp only [runOp,readIndexed,row,Table.row,k,Request.index_word,at_,←Table.taken slot,
          Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | b,other => structured? (env b) other f m

private theorem empty (v : Input b) : (v.val.remaining.toUInt64==0)=!b := by
  have h : v.val.hit.isSome=b := v.property
  rw [v.val.present] at h
  apply Bool.eq_iff_iff.mpr
  simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' v.val.left_fit,←h]
private def reader (p : Checked) (b) : Reader (world b) p where
  primitive := primitive b
  compare op a w := match op,a,w with
    | .eq,.ref .left,.lit n => if h : n=0 then some ⟨!b,fun v => by subst n;exact empty v⟩ else none
    | _,_,_ => none
  calculate op a w := match b,op,a,w with
    | true,.add,.ref .mask,.lit n =>
      if h : n=1 then some ⟨.ref .width,fun v => by
        subst n;change v.val.t.mask+1=v.val.t.width.toUInt64
        rw [v.val.mask,WordMap.mask,UInt64.sub_add_cancel]⟩ else none
    | true,.sub,.ref .left,.lit n =>
      if h : n=1 then some ⟨.ref .rest,fun v => by
        subst n;change v.val.remaining.toUInt64-1=v.val.advance.remaining.toUInt64
        rw [v.val.step v.property]
        have e : (v.val.advance.remaining+1).toUInt64=v.val.advance.remaining.toUInt64+1 := UInt64.ofNat_add ..
        rw [e,UInt64.add_sub_cancel]⟩ else none
    | _,_,_,_ => none

def certify? (p : Checked) (q : CheckedProc) : Option (Implementation spec p q) :=
  let paths : Cases spec Bool Mark Part p := ⟨[false,true],by decide,live,world,pat,meaning,reader p⟩
  paths.certify? q
end Vive.Core.Reference.Library.MapScan.Mutable
