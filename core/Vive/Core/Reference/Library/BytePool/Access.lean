-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Model
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Cases

/-! For each shared ordinal read, distinguish a missing row, an invalid
    byte interval, and a live spelling. The payload needs only the row. -/
namespace Vive.Core.Reference.Library.BytePool.Access
open Adapter

inductive Query where
  | length (table : Bool) | finish | payload | spelling | pair (table : Bool)

def spec : Query → Request → Call
  | .length t => Length.spec t
  | .finish => Finish.spec
  | .payload => Payload.spec
  | .spelling => Key.spec
  | .pair t => Pair.spec t

inductive State where | missing | outside | valid deriving DecidableEq
def State.live (s : State) := s != .missing
def State.backed (s : State) := s == .valid

structure Sample (s : State) where
  r : Request
  row : Entry
  key : Value
  at_ : r.row = if s.live then some row else none
  bytes : s.live → r.pool.spelling row = if s.backed then some key else none

theorem covers (r : Request) : ∃ (s : State) (x : Sample s), x.r=r := by
  cases present : r.row with
  | none => exact ⟨.missing,⟨r,⟨0,0,.word 0⟩,.word 0,present,fun h => by contradiction⟩,rfl⟩
  | some e =>
    cases window : r.pool.spelling e with
    | none => exact ⟨.outside,⟨r,e,.word 0,present,fun _ => window⟩,rfl⟩
    | some v => exact ⟨.valid,⟨r,e,v,present,fun _ => window⟩,rfl⟩

inductive Mark where | id | length | start | size deriving DecidableEq
inductive Part where | bytes | rows | index | key | value deriving DecidableEq
abbrev Data := Adapter.Payload Mark Part
abbrev Slot := Symbol Mark Data

def env (y : Sample s) : Env Mark Part where
  scalar
    | .id => y.r.id
    | .length => y.r.pool.entries.size.toUInt64
    | .start => y.row.start
    | .size => y.row.size
  object
    | .bytes => y.r.pool.data
    | .rows => y.r.pool.rows
    | .index => y.r.index
    | .key => y.key
    | .value => y.row.payload
  policy := y.r.policy
  memory n := if n=0 then y.r.mem else release y.r.index y.r.mem

abbrev world (s : State) := World.structured (env (s:=s))
private def data : Data := .tuple [.atom .bytes,.atom .rows]
private def owned (table : Bool) : Data := if table then .tuple [.atom .index,data] else data
def loan (x : Data) : Slot := .object (.ref x)
def key : Slot := .object (.atom .key)
private def payload : Slot := loan (.atom .value)
private def pick (ok : Bool) (v : Slot) : Pattern Mark Data :=
  let src := loan data
  let id_ := Symbol.word (.ref .id)
  ⟨#[src,id_,.vacant],ok,#[src,id_,if ok then v else .vacant],0⟩

def pattern (q : Query) (s : State) : Pattern Mark Data :=
  match q with
  | .length t => ⟨#[loan (owned t),.vacant],true,#[loan (owned t),.word (.ref .length)],0⟩
  | .finish => ⟨#[.object (owned true),.vacant],true,#[.vacant,.object data],1⟩
  | .payload => pick s.live payload
  | .spelling => pick s.backed key
  | .pair t =>
    let src := loan (owned t)
    let id_ := Symbol.word (.ref .id)
    ⟨#[src,id_,.vacant,.vacant],s.backed,
      #[src,id_,if s.backed then key else .vacant,if s.backed then payload else .vacant],0⟩

theorem meaning (q : Query) (y : Sample s) : (pattern q s).eval (world s y)=spec q y.r := by
  cases q with
  | length t => cases t <;>rfl
  | finish => rfl
  | payload => simp only [spec,Payload.spec,Payload.result,y.at_];cases s <;>first | rfl | contradiction
  | spelling =>
    simp only [spec,Key.spec,Key.result,y.at_]
    by_cases live : s.live
    · simp only [if_pos live,Option.bind,y.bytes live];cases s <;>first | rfl | contradiction
    · cases s <;> first | rfl | contradiction
  | pair t =>
    simp only [spec,Pair.spec,Pair.result,y.at_]
    by_cases live : s.live
    · simp only [if_pos live,Option.bind,Pair.selected,y.bytes live];cases t <;>cases s <;>first | rfl | contradiction
    · cases t <;>cases s <;> first | rfl | contradiction

private def entry := loan (.tuple [.word (.ref .start),.word (.ref .size),.atom .value])

private def primitive (s : State) (op : Op) (f : Template Mark Data) (m : Nat) :
    Option (Adapter.Effect (world s) op f m) := match op with
  | .len dst i =>
    if h : f.object? i=some (.ref (.atom .rows)) then
      some ⟨true,f.set! dst (.word (.ref .length)),m,fun y => by
        have live : liveAt ((world s y).slots f) i=.ok (.reference y.r.pool.rows) := (world s y).held h
        simp only [runOp,y.r.pool.length live,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .drop i =>
    if h : f.object? i=some (.atom .index) ∧ m=0 then
      some ⟨true,f.set! i .vacant,1,fun y => by
        simp only [runOp,(world s y).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else structured? env (.drop i) f m
  | .borrowCell dst i a =>
    if h : f.object? i=some (.ref (.atom .rows)) ∧ f.number? a=some (.ref .id) then
      some ⟨s.live,if s.live then f.set! dst entry else f,m,fun y => by
        have live : liveAt ((world s y).slots f) i=.ok (.reference y.r.pool.rows) := (world s y).held h.1
        have at_ : readArg ((world s y).slots f) a=.ok y.r.id := (world s y).arg h.2
        have row := y.at_
        unfold Request.row at row
        dsimp only
        rw [y.r.pool.borrow live at_,row]
        cases s.live <;>simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;>rfl⟩
    else none
  | .openSlice dst i a b =>
    if h : s.live ∧ f.object? i=some (.ref (.atom .bytes)) ∧
        f.number? a=some (.ref .start) ∧ f.number? b=some (.ref .size) then
      some ⟨s.backed,if s.backed then f.set! dst key else f,m,fun y => by
        have live : liveAt ((world s y).slots f) i=.ok (.reference y.r.pool.data) := (world s y).held h.2.1
        have lo : readArg ((world s y).slots f) a=.ok y.row.start := (world s y).arg h.2.2.1
        have size : readArg ((world s y).slots f) b=.ok y.row.size := (world s y).arg h.2.2.2
        dsimp only
        rw [y.r.pool.openKey y.row live lo size,y.bytes h.1]
        cases s.backed <;>simp only [Bool.false_eq_true,↓reduceIte,Env.put] <;>rfl⟩
    else none
  | op => structured? env op f m

def paths (q : Query) (p : Checked) : Family (spec q) State Mark Data p :=
  ⟨[.missing,.outside,.valid],by intro s;cases s <;>decide,Sample,fun _ x=>x.r,covers,world,pattern q,
    fun _ x=>meaning q x,fun s=>{primitive:=primitive s}⟩

def certify? (q : Query) (p : Checked) := (paths q p).certify?

end Vive.Core.Reference.Library.BytePool.Access
