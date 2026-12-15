-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Edit.Model
import Vive.Core.Reference.Library.Adapter.Objects
import Vive.Core.Reference.Library.Body

/-! Track the two endpoints, the bytes read before a swap and
    memory after each store on the selected path. -/
namespace Vive.Core.Reference.Library.Bytes.Edit.Loop
open Reverse (mirror)
open Adapter

inductive Key where
  | size | given | low | high | next | last | left | right
  deriving DecidableEq
abbrev Num := Number Key
abbrev Frame := Template Key Unit
def num (k : Key) : Symbol Key Unit := .word (.ref k)
def frame (q : Query) (result : Symbol Key Unit) : Frame :=
  fields q (.object ()) (num .given) result

def world (d : Point q t) : Env Key Unit where
  scalar
    | .size => d.r.v.length.toUInt64 | .given => d.r.b.toUInt64
    | .low => d.i.toUInt64 | .high => (d.r.v.length-d.i).toUInt64
    | .next => (d.i+1).toUInt64 | .last => (mirror d.r.v d.i).toUInt64
    | .left => (Bytes.byte d.m d.r.v d.i).toUInt64 | .right => (Reverse.content d.r.v d.m d.i).toUInt64
  object _ := .byteView d.r.v
  memory := d.memory
  policy := d.r.policy
  saved := d.saved

def limit : Query → Key | .fill => .size | .reverse => .high
private theorem guard_ (d : Point q t) (h : d.i ≤ units q d.r.v) :
    IR.Cmp.lt.eval (world d |>.scalar .low) (world d |>.scalar (limit q)) = decide (d.i < units q d.r.v) := by
  have size := d.r.size
  unfold sized at size
  cases q <;> simp only [units] at h ⊢
  · exact cmp_lt (by omega) size
  · change IR.Cmp.lt.eval d.i.toUInt64 (d.r.v.length-d.i).toUInt64 = _
    rw [cmp_lt (by omega) (by omega)]
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

private theorem ordered (d : Point .reverse (.lap b)) :
    IR.Cmp.lt.eval (world d |>.scalar .low) (world d |>.scalar .last) = b := by
  have size := d.r.size
  have hit := d.inside
  unfold sized at size
  change IR.Cmp.lt.eval d.i.toUInt64 (mirror d.r.v d.i).toUInt64 = b
  rw [cmp_lt (by omega) (by unfold mirror;omega),d.path.2 rfl]

private theorem carry (d : Point q (.lap b)) :
    IR.Cmp.le.eval d.i.toUInt64 (d.i+1).toUInt64 = true := by
  have hit := d.inside
  have size := d.r.size
  unfold sized at size
  rw [cmp_le (by omega) (by omega),decide_eq_true (by omega)]

private theorem borrow (d : Point q (.lap b)) :
    IR.Cmp.le.eval 1 (d.r.v.length-d.i).toUInt64 = true := by
  have hit := d.inside
  have size := d.r.size
  unfold sized at size
  exact (cmp_le (a:=1) (b:=d.r.v.length-d.i) (by decide) (by omega)).trans (decide_eq_true (by omega))

def compare (q : Query) (t : Turn) (op : IR.Cmp) (a b : Num) :
    Option (Comparison (world (q:=q) (t:=t)) op a b) :=
  match q,t,op,a,b with
  | _,_,.le,.ref .given,.lit 255 => some ⟨true,fun d => decide_eq_true (byte_fits d.r.b)⟩
  | _,_,.le,.ref .left,.lit 255 => some ⟨true,fun d => decide_eq_true (byte_fits (Bytes.byte d.m d.r.v d.i))⟩
  | _,_,.le,.ref .right,.lit 255 => some ⟨true,fun d => decide_eq_true (byte_fits (Reverse.content d.r.v d.m d.i))⟩
  | _,.lap _,.le,.ref .low,.lit 18446744073709551614 => some ⟨true,fun d => by
    have hit := d.inside
    have size := d.r.size
    change d.r.v.length < 2^64 at size
    exact (cmp_le (a:=d.i) (b:=18446744073709551614) (by change d.i < 2^64;omega) (by decide)).trans
      (decide_eq_true (by omega))⟩
  | _,.lap _,.le,.ref .low,.ref .next => some ⟨true,carry⟩
  | _,.lap _,.le,.lit 1,.ref .high => some ⟨true,borrow⟩
  | .reverse,.lap pair,.lt,.ref .low,.ref .last => some ⟨pair,ordered⟩
  | q,.lap _,.lt,.ref .low,.ref k => if eq : k=limit q then
    some ⟨true,fun d => by subst k; exact (guard_ d (Nat.le_of_lt d.path.1)).trans (decide_eq_true d.path.1)⟩ else none
  | q,.stop,.lt,.ref .low,.ref k => if eq : k=limit q then
    some ⟨false,fun d => by subst k; exact (guard_ d (Nat.le_of_eq d.path)).trans (decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_eq d.path.symm)))⟩ else none
  | _,_,_,_,_ => none

def calculate (q : Query) (t : Turn) (op : IR.Bin) (a b : Num) :
    Option (Calculation (world (q:=q) (t:=t)) op a b) :=
  match t,op,a,b with
  | .lap _,.add,.ref .low,.lit 1 => some ⟨.ref .next,fun d => (UInt64.ofNat_add d.i 1).symm⟩
  | .lap _,.sub,.ref .high,.lit 1 => some ⟨.ref .last,fun d =>
      word_sub (a:=d.r.v.length-d.i) (b:=1) (by have := d.inside;omega)⟩
  | _,_,_,_ => none

private theorem view (d : Point q t) (s : Frame) (h : s.object? i=some ()) :
    readByteView ((world d).slots s) i = .ok d.r.v := by
  rw [readByteView,(world d).held h];rfl

private theorem last (d : Point q (.lap b)) : Reverse.mirror d.r.v d.i < d.r.v.length := by
  have := d.inside
  unfold Reverse.mirror;omega

private def given : Query → Key | .fill => .given | .reverse => .right

def reader (p : Checked) (q : Query) (t : Turn) : Reader (world (q:=q) (t:=t)) p where
  compare := compare q t
  calculate := calculate q t
  primitive op s m := match q,t,op,m with
    | _,_,.len ..,_ => s.length? () .size fun x => ⟨x.r.v.length,rfl,rfl⟩
    | _,.lap _,.byteLoad dst i a .u8,0 => do
      if h : s.object? i = some () then
        match k : s.number? a with
        | some (.ref .low) => return ⟨true,s.set! dst (num .left),0,fun d => by
          dsimp only;rw [Env.put];exact Bytes.load d.r.size d.inside (view d s h) ((world d).arg k)⟩
        | some (.ref .last) => return ⟨true,s.set! dst (num .right),0,fun d => by
          dsimp only;rw [Env.put];exact Bytes.load d.r.size (last d) (view d s h) ((world d).arg k)⟩
        | _ => none
      else none
    | q,.lap _,.byteStore i a b .u8,0 =>
      if h : s.object? i = some () ∧ s.number? a = some (.ref .low) ∧ s.number? b = some (.ref (given q)) then
        some ⟨true,s,1,fun d => by
          have v := (world d).arg h.2.2
          cases q <;> exact Bytes.store d.r.size d.inside (view d s h.1) ((world d).arg h.2.1) v d.r.external⟩
      else none
    | .reverse,.lap _,.byteStore i a b .u8,1 =>
      if h : s.object? i = some () ∧ s.number? a = some (.ref .last) ∧ s.number? b = some (.ref .left) then
        some ⟨true,s,2,fun d =>
          Bytes.store d.r.size (last d) (view d s h.1) ((world d).arg h.2.1) ((world d).arg h.2.2) d.r.external⟩
      else none
    | _,_,_,_ => none

end Vive.Core.Reference.Library.Bytes.Edit.Loop
