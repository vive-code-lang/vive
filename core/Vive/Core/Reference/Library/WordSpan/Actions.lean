-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSpan.Slots

/-! A live index within the borrowed extent can always be read.
    The unsigned carry guard accepts precisely sums below 2^64.
    A matching-word count stays bounded by the cursor position. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
abbrev Live (q : Operation) (b : Bool) := Input q (.loop (.more b))
private theorem length_ (x : Cursor q) (f : Frame) (src : f.object? i = some ()) :
    let e := values x
    runOp p (e.slots f) m (.len j i) = .ok ⟨true,e.slots (f.set! j (reg .len)),m⟩ := by
  have v : liveAt ((values x).slots f) i = .ok (.span x.r.xs) := (values x).held src
  dsimp only; rw [runOp,readLength,v,Env.put]; rfl

private theorem load (x : Cursor q) (on : x.active) (f : Frame) (src : f.object? i = some ())
    (idx : f.number? a = some (.ref .i)) :
    let e := values x
    runOp p (e.slots f) m (.load j i a) = .ok ⟨true,e.slots (f.set! j (reg .item)),m⟩ := by
  have v : liveAt ((values x).slots f) i = .ok (.span x.r.xs) := (values x).held src
  have w : readArg ((values x).slots f) a = .ok x.i.toUInt64 := (values x).arg idx
  have term : x.r.xs[x.i]? = some x.cell := by
    unfold Cursor.cell get; rw [getElem?_pos x.r.xs _ on]; rfl
  dsimp only
  simp only [runOp,readWords,v,w,UInt64.toNat_ofNat_of_lt' x.fit_pos,term,Env.put,bind,Except.bind,pure,Except.pure]; rfl

def primitive (q : Operation) (k : Phase) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env q k) op f m) := match k,op with
  | k,.len j i =>
    if h : f.object? i = some () then some ⟨true,f.set! j (reg .len),m,fun x => length_ (cursor q k x) f h⟩ else none
  | .loop (.more _),.load j i a =>
    if h : f.object? i = some () ∧ f.number? a = some (.ref .i) then
      some ⟨true,f.set! j (reg .item),m,fun x => load x.val (active x.property).1 f h.1 h.2⟩ else none
  | _,_ => none

theorem carry (a b : UInt64) : a ≤ a+b ↔ a.toNat+b.toNat < 2^64 := by
  have x := a.toNat_lt
  have y := b.toNat_lt
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_add]; omega

private theorem enter (x : Input q (.loop s)) :
    IR.Cmp.lt.eval x.val.i.toUInt64 x.val.r.xs.size.toUInt64 = decide (s ≠ .done) := by
  simp only [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' x.val.fit_pos,UInt64.toNat_ofNat_of_lt' x.val.r.fits]
  change decide x.val.active = _
  cases s
  · simp [stopped x.property]
  · simp [(active x.property).1]

private theorem noCarry (x : Live .total b) :
    IR.Cmp.le.eval x.val.acc.toUInt64 x.val.plus.toUInt64 = b := by
  have test : decide (x.val.acc+x.val.cell.toNat < 2^64) = b := (active x.property).2
  unfold Cursor.plus
  change decide (x.val.acc.toUInt64 ≤ UInt64.ofNat (x.val.acc+x.val.cell.toNat)) = _
  rw [UInt64.ofNat_add,UInt64.ofNat_toNat]
  simpa only [carry,UInt64.toNat_ofNat_of_lt' x.val.fit] using test

private theorem countSafe (x : Live .count b) :
    IR.Cmp.le.eval x.val.acc.toUInt64 (x.val.acc+1).toUInt64 = true := by
  have ok := x.val.countFit (active x.property).1
  change decide (_ ≤ _) = true
  apply decide_eq_true
  rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' x.val.fit,UInt64.toNat_ofNat_of_lt' ok]; omega

private theorem match_ (x : Live q b) (h : q ≠ .total) : IR.Cmp.eq.eval x.val.cell x.val.r.key = b := by
  have test := (active x.property).2
  rw [Cursor.test,if_neg h] at test
  have eq : IR.Cmp.eq.eval x.val.cell x.val.r.key = decide x.val.hit := by
    apply Bool.eq_iff_iff.mpr
    simp only [IR.Cmp.eval,beq_iff_eq,decide_eq_true_eq]; rfl
  exact eq.trans test

def compare (q : Operation) (k : Phase) (op : IR.Cmp) (a b : Number Mark) : Option (Comparison (env q k) op a b) :=
  match q,k,op,a,b with
  | _,.loop s,.lt,.ref .i,.ref .len => some ⟨decide (s ≠ .done),enter⟩
  | .total,.loop (.more p),.le,.ref .acc,.ref .added => some ⟨p,noCarry⟩
  | .count,.loop (.more _),.le,.ref .acc,.ref .added => some ⟨true,countSafe⟩
  | q,.loop (.more p),.eq,.ref .item,.ref .key => if h : q ≠ .total then some ⟨p,fun x => match_ x h⟩ else none
  | _,_,_,_,_ => none

def calculate (q : Operation) (k : Phase) (op : IR.Bin) (a b : Number Mark) : Option (Calculation (env q k) op a b) :=
  match q,op,a,b with
  | _,.add,.ref .i,.lit w =>
    if h : w=1 then some ⟨.ref .next,fun _ => by subst w; exact (UInt64.ofNat_add ..).symm⟩ else none
  | .count,.add,.ref .acc,.lit w =>
    if h : w=1 then some ⟨.ref .added,fun _ => by subst w; exact (UInt64.ofNat_add ..).symm⟩ else none
  | .total,.add,.ref .acc,.ref .item => some ⟨.ref .added,fun x => by
      let c := cursor .total k x
      change c.acc.toUInt64+c.cell=(c.acc+c.cell.toNat).toUInt64; simp⟩
  | _,_,_,_ => none

end Vive.Core.Reference.Library.WordSpan
