-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Model
import Vive.Core.Reference.Library.Adapter.Structure

/-! Closing an occupied ticket uses its saved position, key and hash.
    Both kinds of ticket can lend their key without changing the table. -/
namespace Vive.Core.Reference.Library.MapEntry
open Adapter
structure Request where
  table : MapScan.Table
  pos : UInt64
  pair : MapScan.Pair
  policy : RunPolicy
  mem : Memory
def Request.ticket (x : Request) :=
  Value.record [x.table.owner,.word x.pos,.word x.pair.hash,x.pair.key]
def Request.free (x : Request) :=
  match x.table.cells[x.pos.toNat]? with
  | some none => true
  | _ => false
def Request.installed (x : Request) :=
  Value.indexed (x.table.len+1) (x.table.cells.set! x.pos.toNat x.pair.bucket)

inductive Action where | key | cancel | restore
def spec (a : Action) (x : Request) : Call :=
  let give (args out : Slots) (ok : Bool) : Call := ⟨args,x.mem,x.policy,0,ok,out,x.mem⟩
  match a with
  | .key => give #[some x.ticket.reference,none] #[some x.ticket.reference,some x.pair.key.reference] true
  | .cancel => give #[some x.ticket,none,none] #[none,some x.table.owner,some x.pair.key] true
  | .restore =>
    let args := #[some x.ticket,some x.pair.value,none]
    if x.free then give args #[none,none,some (.record [x.installed,.word x.table.mask])] true
    else give args args false

inductive Mark where | pos | mask | tag deriving DecidableEq
inductive Item where | row | written | key | value deriving DecidableEq
abbrev Part := Payload Mark Item
abbrev Frame := Structured Mark Item
private def num (m : Mark) : Part := .word (.ref m)
private def table (bank : Item) : Part := .tuple [.atom bank,num .mask]
private def ticket : Part := .tuple [table .row,num .pos,num .tag,.atom .key]
private def pair : Part := .tuple [num .tag,.atom .key,.atom .value]
private abbrev Input b := Sample Request.free b
private def env (b : Bool) (x : Input b) : Env Mark Item where
  scalar
    | .pos => x.val.pos | .mask => x.val.table.mask | .tag => x.val.pair.hash
  object
    | .row => x.val.table.row | .written => x.val.installed
    | .key => x.val.pair.key | .value => x.val.pair.value
  policy := x.val.policy
  memory _ := x.val.mem
  units := 0
private abbrev world b := World.structured (env b)
private def pat (a : Action) (b : Bool) : Pattern Mark Part :=
  match a with
  | .key =>
    let t := Symbol.object (.ref ticket)
    ⟨#[t,.vacant],true,#[t,.object (.ref (.atom .key))],0⟩
  | .cancel => ⟨#[.object ticket,.vacant,.vacant],true,#[.vacant,.object (table .row),.object (.atom .key)],0⟩
  | .restore =>
    let args : Frame := #[.object ticket,.object (.atom .value),.vacant]
    ⟨args,b,if b then #[.vacant,.vacant,.object (table .written)] else args,0⟩

private theorem meaning (a) (b) (x : Input b) : (pat a b).eval (world b x)=spec a x.val := by
  cases a <;> try rfl
  have h : x.val.free=b := x.property
  cases b <;> simp only [spec,h] <;> rfl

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
  | .sput i a v =>
    if h : f.object? i=some (.atom .row) ∧ f.number? a=some (.ref .pos) ∧ f.object? v=some pair then
      some (put b f m i a v h.1 h.2.1 h.2.2)
    else none
  | other => structured? (env b) other f m
def paths (a : Action) (p : Checked) : Cases (spec a) Bool Mark Part p :=
  ⟨[false,true],by decide,Request.free,world,pat a,meaning a,fun b => {primitive:=primitive b}⟩
def certify? (a : Action) (p : Checked) (q : CheckedProc) := (paths a p).certify? q
end Vive.Core.Reference.Library.MapEntry
