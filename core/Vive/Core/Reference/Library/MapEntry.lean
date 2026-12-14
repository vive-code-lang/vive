-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Model
import Vive.Core.Reference.Library.Adapter.Structure

/-! Closing an occupied ticket uses its saved position, key and hash.
    Filter and mutable visits use the same installation and also
    record where to continue and how many residents remain. -/
namespace Vive.Core.Reference.Library.MapEntry
open Adapter
structure Request where
  table : MapScan.Table
  pos : UInt64
  pair : MapScan.Pair
  policy : RunPolicy
  mem : Memory
  left : UInt64 := 0
inductive Form where | entry | scan (iter : Bool)
def wrap (iter : Bool) (v : Value) := if iter then Value.record [v] else v
def scan (row : Value) (mask pos left : UInt64) := Value.record [row,.word mask,.word pos,.word left]
def Request.cursor (x : Request) := scan x.table.row x.table.mask x.pos x.left
def Request.ticket (x : Request) : Form → Value
  | .entry => .record [x.table.owner,.word x.pos,.word x.pair.hash,x.pair.key]
  | .scan iter => wrap iter (.record [x.cursor,.word x.pair.hash,x.pair.key])
def Request.free (x : Request) :=
  match x.table.cells[x.pos.toNat]? with
  | some none => true
  | _ => false
def Request.installed (x : Request) :=
  Value.indexed (x.table.len+1) (x.table.cells.set! x.pos.toNat x.pair.bucket)

def Request.next (x : Request) := (x.pos+1) &&& x.table.mask
def Request.restored (x : Request) : Form → Value
  | .entry => .record [x.installed,.word x.table.mask]
  | .scan iter => wrap iter (scan x.installed x.table.mask x.next x.left)
inductive Action where
  | key (kind : Form) | cancel | restore (kind : Form)
  | begin_ (iter : Bool) | finish (iter : Bool) | len
def spec (a : Action) (x : Request) : Call :=
  let give (args out : Slots) (ok : Bool) : Call := ⟨args,x.mem,x.policy,0,ok,out,x.mem⟩
  match a with
  | .begin_ iter =>
    let pos := if iter then 0 else x.table.mask+1
    let t := wrap iter (scan x.table.row x.table.mask pos x.table.len.toUInt64)
    give #[some x.table.owner,none] #[none,some t] true
  | .finish iter => give #[some (wrap iter x.cursor),none] #[none,some x.table.owner] true
  | .len =>
    let t := some (wrap true x.cursor).reference
    give #[t,none] #[t,word x.left] true
  | .key k =>
    let t := some (x.ticket k).reference
    give #[t,none] #[t,some x.pair.key.reference] true
  | .cancel => give #[some (x.ticket .entry),none,none] #[none,some x.table.owner,some x.pair.key] true
  | .restore k =>
    let args := #[some (x.ticket k),some x.pair.value,none]
    if x.free then give args #[none,none,some (x.restored k)] true
    else give args args false

inductive Mark where | pos | mask | tag | left | size | limit | succ | next deriving DecidableEq
inductive Item where | row | written | key | value deriving DecidableEq
abbrev Part := Payload Mark Item
abbrev Frame := Structured Mark Item
private def num (m : Mark) : Part := .word (.ref m)
private def table (bank : Item) : Part := .tuple [.atom bank,num .mask]
private def wrapped (iter : Bool) (t : Part) := if iter then Payload.tuple [t] else t
private def state (bank : Item) (pos : Part) (count : Mark) : Part := .tuple [.atom bank,num .mask,pos,num count]
private def cursor := state .row (num .pos) .left
private def ticket : Form → Part
  | .entry => .tuple [table .row,num .pos,num .tag,.atom .key]
  | .scan iter => wrapped iter (.tuple [cursor,num .tag,.atom .key])
private def done : Form → Part
  | .entry => table .written
  | .scan iter => wrapped iter (state .written (num .next) .left)
private def pair : Part := .tuple [num .tag,.atom .key,.atom .value]
private abbrev Input b := Sample Request.free b
private def env (b : Bool) (x : Input b) : Env Mark Item where
  scalar
    | .pos => x.val.pos | .mask => x.val.table.mask | .tag => x.val.pair.hash
    | .left => x.val.left | .size => x.val.table.len.toUInt64 | .limit => x.val.table.mask+1
    | .succ => x.val.pos+1 | .next => x.val.next
  object
    | .row => x.val.table.row | .written => x.val.installed
    | .key => x.val.pair.key | .value => x.val.pair.value
  policy := x.val.policy
  memory _ := x.val.mem
  units := 0
private abbrev world b := World.structured (env b)
private def pat (a : Action) (b : Bool) : Pattern Mark Part :=
  match a with
  | .begin_ iter =>
    let pos := if iter then .word (.lit 0) else num .limit
    ⟨#[.object (table .row),.vacant],true,#[.vacant,.object (wrapped iter (state .row pos .size))],0⟩
  | .finish iter => ⟨#[.object (wrapped iter cursor),.vacant],true,#[.vacant,.object (table .row)],0⟩
  | .len =>
    let t := Symbol.object (.ref (wrapped true cursor))
    ⟨#[t,.vacant],true,#[t,.word (.ref .left)],0⟩
  | .key k =>
    let t := Symbol.object (.ref (ticket k))
    ⟨#[t,.vacant],true,#[t,.object (.ref (.atom .key))],0⟩
  | .cancel => ⟨#[.object (ticket .entry),.vacant,.vacant],true,#[.vacant,.object (table .row),.object (.atom .key)],0⟩
  | .restore k =>
    let args : Frame := #[.object (ticket k),.object (.atom .value),.vacant]
    ⟨args,b,if b then #[.vacant,.vacant,.object (done k)] else args,0⟩

private theorem meaning (a) (b) (x : Input b) : (pat a b).eval (world b x)=spec a x.val := by
  have h : x.val.free=b := x.property
  cases a with
  | key k => cases k <;> first | rfl | (rename_i iter; cases iter <;> rfl)
  | restore k =>
    cases b <;> simp only [spec,h] <;> cases k <;> first | rfl | (rename_i iter;cases iter <;> rfl)
  | cancel | len => rfl
  | begin_ iter | finish iter => cases iter <;> rfl

private def put (b : Bool) (f : Frame) (m i pos v)
    (row : f.object? i=some (.atom .row)) (at_ : f.number? pos=some (.ref .pos))
    (item : f.object? v=some pair) : Adapter.Effect (world b) (.sput i pos v) f m :=
  let filled := (f.set! v .vacant).set! i (.object (.atom .written))
  ⟨b,if b then filled else f,m,fun x => by
    have bank : readIndexed ((world b x).slots f) i=.ok (x.val.table.len,x.val.table.cells) := by
      rw [readIndexed,(world b x).held row];rfl
    have value : liveAt ((world b x).slots f) v=.ok x.val.pair.bucket := (world b x).held item
    have where_ : readArg ((world b x).slots f) pos=.ok x.val.pos := (world b x).arg at_
    simp only [runOp,bank,where_,bind,Except.bind]
    have h : x.val.free=b := x.property
    unfold Request.free at h
    cases slot : x.val.table.cells[x.val.pos.toNat]? with
    | none => rw [slot] at h;cases h;rfl
    | some cell =>
      cases cell <;> rw [slot] at h <;> cases h
      · simp only [value,filled,Env.put,↓reduceIte,pure,Except.pure];rfl
      · rfl⟩
private def primitive (b : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .slen n i =>
    if h : f.object? i=some (.atom .row) then
      some ⟨true,f.set! n (.word (.ref .size)),m,fun x => by
        have src : readIndexed ((world b x).slots f) i=.ok (x.val.table.len,x.val.table.cells) := by
          rw [readIndexed,(world b x).held h];rfl
        simp only [runOp,src,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .sput i a v =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .pos) ∧ f.object? v=some pair then
      some (put b f m i a v h.1 h.2.1 h.2.2)
    else none
  | other => structured? (env b) other f m
private def reader (p : Checked) (b) : Reader (world b) p where
  primitive := primitive b
  calculate f a y := match f,a,y with
    | .add,.ref .mask,.lit n => if h : n=1 then some ⟨.ref .limit,fun _ => by subst n;rfl⟩ else none
    | .add,.ref .pos,.lit n => if h : n=1 then some ⟨.ref .succ,fun _ => by subst n;rfl⟩ else none
    | .band,.ref .succ,.ref .mask => some ⟨.ref .next,fun _ => rfl⟩
    | _,_,_ => none
def paths (a : Action) (p : Checked) : Cases (spec a) Bool Mark Part p :=
  ⟨[false,true],by decide,Request.free,world,pat a,meaning a,reader p⟩
def certify? (a : Action) (p : Checked) (q : CheckedProc) := (paths a p).certify? q
end Vive.Core.Reference.Library.MapEntry
