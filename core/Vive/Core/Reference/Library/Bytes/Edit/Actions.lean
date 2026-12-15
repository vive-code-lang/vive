-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Edit.Model
import Vive.Core.Reference.Library.Adapter.Objects
import Vive.Core.Reference.Library.Body

/-! Track the two endpoints, the bytes read before a swap and
    memory after each store on the selected path. -/
namespace Vive.Core.Reference.Library.Bytes.Edit.Loop
open Reverse (mirror width right layout)
open Adapter

inductive Key where
  | size | given | repeated | high | plus (distance : Nat) | index (right : Bool) | loaded (right : Bool)
  deriving DecidableEq
@[match_pattern] abbrev Key.low := Key.index false
@[match_pattern] abbrev Key.last := Key.index true
abbrev Num := Number Key
abbrev Frame := Template Key Unit
def num (k : Key) : Symbol Key Unit := .word (.ref k)
def frame (q : Query) (result : Symbol Key Unit) : Frame :=
  fields q (.object ()) (num .given) result

private def pos (d : Point q t) (side : Bool) := if side then right d.r.v t.packed d.i else d.i

def repeatByte (b : UInt8) := b.toUInt64 * 0x0101010101010101

def world (d : Point q t) : Env Key Unit where
  scalar
    | .size => d.r.v.length.toUInt64 | .given => d.r.b.toUInt64
    | .repeated => repeatByte d.r.b
    | .high => (d.r.v.length-d.i).toUInt64 | .plus k => (d.i+k).toUInt64
    | .index side => (pos d side).toUInt64
    | .loaded side => d.r.v.wordAt d.m (pos d side) (layout t.packed side)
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
  · exact cmp_lt (a:=d.i) (by omega) size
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

private def ahead : Turn → Nat | .lap _ => 1 | .batch .. => 8 | _ => 0
private theorem small (d : Point q t) : d.i + ahead t < UInt64.size := by
  have size := d.r.size
  change d.r.v.length < 2^64 at size
  change d.i+ahead t < 2^64
  cases t with
  | enter => rw [show d.i=0 from d.path]; decide
  | stop => rw [show d.i=units q d.r.v from d.path]; cases q <;> simp only [units,ahead] <;> omega
  | lap _ => have := d.inside; change d.i+1 < 2^64;omega
  | batch _ _ => have := d.path.2.1; change d.i+8 < 2^64;omega

def compare (q : Query) (t : Turn) (op : IR.Cmp) (a b : Num) :
    Option (Comparison (world (q:=q) (t:=t)) op a b) :=
  match q,t,op,a,b with
  | _,_,.le,.ref .given,.lit 255 => some ⟨true,fun d => decide_eq_true (byte_fits d.r.b)⟩
  | _,t,.le,.ref (.loaded side),.lit 255 => if h : t.packed=false then some ⟨true,fun d => by
      have ok := CopyBytes.value_fits d.r.v d.m (pos d side) (layout t.packed side)
      have eq : (layout t.packed side).maxValue = 255 := by rw [h]; change ByteLayout.u8.maxValue = 255;decide
      rw [eq] at ok; exact decide_eq_true ok⟩ else none
  | _,t,.le,.ref .low,.lit k => if h : UInt64.size ≤ k.toNat+ahead t+1 then
      some ⟨true,fun d => by
        have := small d
        apply decide_eq_true
        change d.i.toUInt64 ≤ k
        rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' (by omega)]
        omega⟩ else none
  | _,t,.le,.ref .low,.ref (.plus n) => if h : n≤ahead t then some ⟨true,fun d => by
      have := small d
      exact (cmp_le (a:=d.i) (b:=d.i+n) (by omega) (by omega)).trans (decide_eq_true (by omega))⟩ else none
  | _,.batch w more,.le,.ref (.plus n),.ref .high => if h : n=minimum w then some ⟨more,fun d => by
      subst n
      have bound : minimum w ≤ 8 := by cases w <;> decide
      have ok : d.i+8<UInt64.size := small d
      have size := d.r.size
      unfold sized at size
      exact (cmp_le (a:=d.i+minimum w) (b:=d.r.v.length-d.i) (by omega) (by omega)).trans d.path.2.2⟩ else none
  | _,t,.le,.lit k,.ref .high => if h : t.moving ∧ k.toNat ≤ width t.packed then some ⟨true,fun d => by
      have f := d.room h.1
      have size := d.r.size
      unfold sized at size
      apply decide_eq_true
      change k ≤ (d.r.v.length-d.i).toUInt64
      rw [UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' (by omega)]
      omega⟩ else none
  | .reverse,.lap pair,.lt,.ref .low,.ref .last => some ⟨pair,ordered⟩
  | q,.lap _,.lt,.ref .low,.ref k => if eq : k=limit q then
    some ⟨true,fun d => by subst k; exact (guard_ d (Nat.le_of_lt d.path.1)).trans (decide_eq_true d.path.1)⟩ else none
  | q,.stop,.lt,.ref .low,.ref k => if eq : k=limit q then
    some ⟨false,fun d => by subst k; exact (guard_ d (Nat.le_of_eq d.path)).trans (decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_eq d.path.symm)))⟩ else none
  | _,_,_,_,_ => none

def calculate (q : Query) (t : Turn) (op : IR.Bin) (a b : Num) :
    Option (Calculation (world (q:=q) (t:=t)) op a b) :=
  match t,op,a,b with
  | _,.add,.ref .low,.lit n => some ⟨.ref (.plus n.toNat),fun d => word_sum d.i n⟩
  | t,.sub,.ref .high,.lit n => if h : t.moving ∧ n.toNat = width t.packed then
      some ⟨.ref .last,fun d => by
        have f := d.room h.1
        change (d.r.v.length-d.i).toUInt64 - n = (right d.r.v t.packed d.i).toUInt64
        rw [right,←h.2]
        simpa using word_sub (a:=d.r.v.length-d.i) (b:=n.toNat) (by omega)⟩ else none
  | _,_,_,_ => none

private theorem view (d : Point q t) (s : Frame) (h : s.object? i=some ()) :
    readByteView ((world d).slots s) i = .ok d.r.v := by
  rw [readByteView,(world d).held h];rfl

private theorem span (d : Point q t) (moves : t.moving) (side : Bool) :
    pos d side + (layout t.packed side).bytes ≤ d.r.v.length := by
  rw [Reverse.extent]
  have f := d.room moves
  unfold pos right;split <;> omega

private theorem get (d : Point q t) (moves : t.moving) (side : Bool)
    (src : readByteView s i=.ok d.r.v) (index : readArg s a=.ok (pos d side).toUInt64) :
    runOp d.r.policy s d.m (.byteLoad dst i a (layout t.packed side)) =
      .ok ⟨true,s.set! dst (word (d.r.v.wordAt d.m (pos d side) (layout t.packed side))),d.m⟩ := by
  have fit := span d moves side
  have size := d.r.size
  unfold sized at size
  have small : (pos d side).toUInt64.toNat = pos d side := UInt64.toNat_ofNat_of_lt' (by omega)
  simpa only [small] using EqualFields.run_field (m:=d.m) (policy:=d.r.policy) (dst:=dst) src index (by rwa [small])

private theorem put (d : Point .reverse t) (moves : t.moving) (side : Bool)
    (src : readByteView s i=.ok d.r.v) (index : readArg s a=.ok (pos d side).toUInt64)
    (value : readArg s b=.ok (d.r.v.wordAt d.m (pos d (!side)) (layout t.packed (!side)))) :
    runOp d.r.policy s (d.memory (if side then 1 else 0)) (.byteStore i a b (layout t.packed side)) =
      .ok ⟨true,s,d.memory (if side then 2 else 1)⟩ := by
  have fit := span d moves side
  have size := d.r.size
  unfold sized at size
  have small : (pos d side).toUInt64.toNat = pos d side := UInt64.toNat_ofNat_of_lt' (by omega)
  have valid := CopyBytes.value_fits d.r.v d.m (pos d (!side)) (layout t.packed (!side))
  have equal : (layout t.packed (!side)).maxValue = (layout t.packed side).maxValue := by
    cases t.packed <;> cases side <;> rfl
  rw [equal] at valid
  rw [RepeatedStores.run_store_field src index value (by rwa [small]) valid d.r.external,small]
  cases side <;> rfl

def reader (p : Checked) (q : Query) (t : Turn) : Reader (world (q:=q) (t:=t)) p where
  compare := compare q t
  calculate := calculate q t
  primitive op s m := match q,t,op,m with
    | _,_,.len ..,_ => s.length? () .size fun x => ⟨x.r.v.length,rfl,rfl⟩
    | _,t,.byteLoad dst i a l,0 =>
      match k : s.number? a with
      | some (.ref (.index side)) =>
        if h : t.moving ∧ s.object? i=some () ∧ l=layout t.packed side then
          some ⟨true,s.set! dst (num (.loaded side)),0,fun d => by
            dsimp only;rw [Env.put,h.2.2];exact get d h.1 side (view d s h.2.1) ((world d).arg k)⟩
        else none
      | _ => none
    | .fill,.lap _,.byteStore i a b .u8,0 =>
      if h : s.object? i = some () ∧ s.number? a = some (.ref .low) ∧ s.number? b = some (.ref .given) then
        some ⟨true,s,1,fun d =>
          Bytes.store d.r.size d.inside (view d s h.1) ((world d).arg h.2.1) ((world d).arg h.2.2) d.r.external⟩
      else none
    | .reverse,t,.byteStore i a b l,m =>
      match k : s.number? a with
      | some (.ref (.index side)) =>
        if h : t.moving ∧ s.object? i=some () ∧ s.number? b=some (.ref (.loaded (!side))) ∧
            l=layout t.packed side ∧ m=(if side then 1 else 0) then
          some ⟨true,s,if side then 2 else 1,fun d => by
            obtain ⟨moves,obj,value,rfl,rfl⟩ := h
            exact put d moves side (view d s obj) ((world d).arg k) ((world d).arg value)⟩
        else none
      | _ => none
    | _,_,_,_ => none

end Vive.Core.Reference.Library.Bytes.Edit.Loop
