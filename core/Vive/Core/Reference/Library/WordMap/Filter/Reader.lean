-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Filter.Walk

/-! Read the backward occupancy tests and forward transfers from
    the selected program. Check both exits of a forwarding caller. -/
namespace Vive.Core.Reference.Library.WordMap.Filter.Walk
open Adapter
variable {K : Type} [KeyForm K] {f : Frame}
private theorem occupied (v : Input K (.back b)) :
    ((v.val.x.t.buckets v.val.x.read)[v.val.i]?.join).isSome=b := by
  obtain ⟨hit,init,lo,hi,test⟩ := v.property
  rw [Table.buckets_at _ _ v.val.x.read,Option.isSome_map']
  cases b
  · have eq : v.val.i=v.val.x.cut := by have := of_decide_eq_false test;omega
    rw [eq,(Cursor.cutOK hit).2];rfl
  · exact v.val.x.first init _ (of_decide_eq_true test) hi

private def check (b : Bool) (m i a) (src : f.object? i=some (.atom .row))
    (pos : f.number? a=some (.ref .addr)) : Adapter.Effect (world K (.back b)) (.shas i a) f m :=
  ⟨b,f,m,fun v => by
    let x := v.val.x
    have row : liveAt ((world K (.back b) v).slots f) i=.ok (x.t.storage x.read) := (world K (.back b) v).held src
    have idx : readArg ((world K (.back b) v).slots f) a=.ok v.val.i.toUInt64 := (world K (.back b) v).arg pos
    have fit : v.val.i<UInt64.size := Nat.lt_trans v.property.2.2.2.1 x.valid.layout.fits
    have val : ((x.t.buckets x.read)[v.val.i]?.join).isSome=b := occupied v
    simp only [runOp,Table.indexed row,idx,UInt64.toNat_ofNat_of_lt' fit,val,bind,Except.bind,pure,Except.pure]⟩

private def take (b : Bool) (m i a j) (src : f.object? i=some (.atom .row))
    (pos : f.number? a=some (.ref .addr)) : Adapter.Effect (world K (.seek b)) (.stake i a j) f m :=
  ⟨b,if b then (f.set! i (.object (.atom .hole))).set! j bucket.symbol else f,m,fun v => by
    let x := v.val.x
    let r := v.val.i
    have row : liveAt ((world K (.seek b) v).slots f) i=.ok (x.t.storage x.read) := (world K (.seek b) v).held src
    have idx : readArg ((world K (.seek b) v).slots f) a=.ok (x.place r).toUInt64 := (world K (.seek b) v).arg pos
    have hit : x.live := v.property.1
    have hi : r≤x.index := v.property.2.2.1
    have fit : x.place r<UInt64.size := Nat.lt_trans (Cursor.offset hit hi) x.valid.layout.fits
    have test : decide (r=x.index)=b := v.property.2.2.2
    cases b
    · have no : r<x.index := by have := of_decide_eq_false test;omega
      have none_ : x.t.at? (x.place r)=none := Cursor.blank hit v.property.2.1 no
      simp only [runOp,Table.indexed row,idx,UInt64.toNat_ofNat_of_lt' fit,Table.buckets_at _ _ x.read,
        none_,bind,Except.bind,pure,Except.pure];rfl
    · have at_ : x.place r=x.slot := by rw [of_decide_eq_true test];rfl
      rw [at_] at idx fit
      have pair : (x.pair hit).record x.read=x.item.bucket := by rw [Cursor.fields hit];rfl
      dsimp only
      rw [Table.take row idx fit (Cursor.chosen hit),pair,if_pos rfl,Env.put,Env.put];rfl⟩
private def primitive (k : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world K k) op f m) :=
  match k,op with
  | .back b,.shas i a =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .addr) then
      some (check b m i a h.1 h.2) else none
  | .seek b,.stake i a j =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .addr) then
      some (take b m i a j h.1 h.2) else none
  | k,op => structured? (env k) op f m

private theorem count (v : Input K k) : (v.val.x.pending.length.toUInt64==0)=(k==.empty) := by
  have e := v.val.x.present
  have h := v.property
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' v.val.x.fits]
  cases k <;> simp [claim,e] at h <;> simp_all

private def reader (p : Checked) (k) : Reader (world K k) p where
  primitive := primitive k
  compare op a w := match k,op,a,w with
    | k,.eq,.ref .count,.lit n =>
      if h : n=0 then some ⟨k==.empty,fun v => by subst n;exact count v⟩ else none
    | .fresh,.lt,.ref .mask,.ref .start => some ⟨true,fun v => by
        have e := Cursor.starting v.property.1;rw [v.property.2] at e;exact e⟩
    | .active,.lt,.ref .mask,.ref .start => some ⟨false,fun v => by
        have e := Cursor.starting v.property.1;have h := v.property.2
        have no : v.val.x.start.isNone=false := by cases z:v.val.x.start <;> simp_all
        exact e.trans no⟩
    | _,_,_,_ => none
  calculate op a w := match k,op,a,w with
    | _,.sub,.ref .addr,.lit n => if h : n=1 then some ⟨.ref .dec,fun _ => by subst n;rfl⟩ else none
    | _,.add,.ref .addr,.lit n => if h : n=1 then some ⟨.ref .inc,fun _ => by subst n;rfl⟩ else none
    | .back true,.band,.ref .dec,.ref .mask => some ⟨.ref .prev,fun v =>
        Cursor.backward v.val.x.valid.layout v.property.2.2.2.1 (Nat.zero_lt_of_lt (of_decide_eq_true v.property.2.2.2.2))⟩
    | .back false,.band,.ref .inc,.ref .mask => some ⟨.ref .next,fun v =>
        next_op v.val.x.valid.layout v.property.2.2.2.1⟩
    | .seek false,.band,.ref .inc,.ref .mask => some ⟨.ref .next,fun v =>
        next_op v.val.x.valid.layout (Cursor.offset v.property.1 v.property.2.2.1)⟩
    | .seek true,.sub,.ref .count,.lit n =>
      if h : n=1 then some ⟨.ref .less,fun v => by
        subst n;have live := v.property.1;rw [v.val.x.present] at live
        exact (UInt64.ofNat_sub (Nat.pos_of_ne_zero (of_decide_eq_true live))).symm⟩ else none
    | _,_,_,_ => none

private def checker (p : Checked) : Flow.Flexible (scheme K) p := ⟨phases,covers,reader p,sound⟩
private def price (rate : Nat) : Cost := ⟨rate,rate⟩
private theorem run (c : Flow.Proof (scheme K).invariant p q) (vac : VacantLocals q 10) (x : Cursor K) :
    (spec x).runs p q ((price c.rate).bound x.units) := by
  have r := c.runs (entered x)
  have eq : (scheme K).invariant.potential (entered x)=1+x.units := by
    simp only [entered];split <;> first | rfl | split <;> rfl
  rw [eq,Nat.mul_add,Nat.mul_one] at r
  unfold Call.runs
  rw [Machine.frame,entry_vacant_locals vac]
  simp only [entered] at r;split at r <;> first | exact r | split at r <;> exact r
private def loop? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) := do
  if v : VacantLocals q 10 then
    let c ← (checker (K:=K) p).certify? q
    return ⟨price c.rate,run c v⟩
  none
private inductive Arg where | iter | visit | item deriving DecidableEq
private def caller (b : Bool) (v : Sample (Cursor.live (K:=K)) b) : Env Unit Arg :=
  let x := v.val
  {scalar _:=0,object := fun a => match a with | .iter => x.token | .visit => x.ticket | .item => x.item.value
   memory _:=x.mem,policy:=x.policy,units:=x.units}
private def pattern (b : Bool) : Pattern Unit Arg :=
  let args := #[.object .iter,.vacant,.vacant]
  ⟨args,b,if b then #[.vacant,.object .visit,.object .item] else args,0⟩
private theorem meaning (b) (v : Sample (Cursor.live (K:=K)) b) : (pattern b).eval (caller b v)=spec v.val := by
  unfold spec;rw [v.property];cases b <;> rfl
def certify? (p : Checked) (q : CheckedProc) : Option (Implementation (spec (K:=K)) p q) :=
  let paths : Cases spec Bool Unit Arg p := ⟨[false,true],by decide,Cursor.live,caller,pattern,meaning,fun _ => {}⟩
  paths.forward? (loop? p) q
end Vive.Core.Reference.Library.WordMap.Filter.Walk
