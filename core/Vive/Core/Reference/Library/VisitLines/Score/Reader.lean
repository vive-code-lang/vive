-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Walk
import Vive.Core.Reference.Library.Transfer.Visit
import Vive.Core.Reference.Library.Adapter.Structure

/-! Symbolic inputs for a line-weight callback and its
    public caller. The reader verifies the captured limit,
    row counter, length comparison and arithmetic against
    the selected bodies. -/
namespace Vive.Core.Reference.Library.VisitLines.Score

structure Config where
  reversed : Bool
  first : UInt64
  step : UInt64
  deriving Repr,DecidableEq

def Config.capture (c : Config) (limit rows : UInt64) :=
  Value.record (if c.reversed then [.word rows,.word limit] else [.word limit,.word rows])

def count (v : ByteView) := v.length.toUInt64
def fits (limit : UInt64) (part : ByteView) := decide (count part ≤ limit)

structure Input where
  data : ByteView
  limit : UInt64
  rows : UInt64
  total : UInt64
  policy : RunPolicy
  mem : Memory

def Input.next (x : Input) (c : Config) := x.rows+c.step
def Input.weight (x : Input) (c : Config) := count x.data * x.next c

inductive Word where | size | limit | rows | next | weight | total | answer deriving DecidableEq
abbrev Num := Adapter.Number Word
abbrev Cell := Adapter.Symbol Word (Adapter.Payload Word Unit)
abbrev Cells := Adapter.Structured Word Unit
abbrev Point := Transfer.Point Word (Adapter.Payload Word Unit)

def scalar (c : Config) (s : Input) : Word → UInt64
  | .size => count s.data
  | .limit => s.limit
  | .rows => s.rows
  | .next => s.next c
  | .weight => s.weight c
  | .total => s.total
  | .answer => s.total+s.rows

def state (c : Config) (s : Input) : Adapter.Env Word Unit :=
  ⟨scalar c s,fun _ => .byteView s.data,s.policy,fun _ => s.mem,0,#[]⟩

abbrev Valid (s : Input) (b : Option Bool) := ∀ tag, b = some tag → fits s.limit s.data = tag
abbrev Sample (b : Option Bool) := {x : Input // Valid x b}
abbrev env (c : Config) (b : Option Bool) (s : Sample b) := (state c s.val).structured
def part : Cell := .object (.atom ())
def val (w : Word) : Cell := .word (.ref w)
def capture (c : Config) (n : Num) : Cell :=
  let xs := if c.reversed then [.word n,.word (.ref .limit)] else [.word (.ref .limit),.word n]
  .object (.tuple xs)
def input (c : Config) : Cells := #[capture c (.ref .rows),part,.vacant]
def output (c : Config) (tag : Bool) : Cells :=
  if tag then #[capture c (.ref .next),part,val .weight] else input c

def request : Cells := #[part,val .limit,.vacant]
def params (c : Config) : Cells := #[capture c (.lit c.first),part,.vacant]
def received (c : Config) (tag : Bool) : Cells := #[capture c (.ref .rows),part,if tag then val .total else .vacant]
def final_ (tag : Bool) : Cells := #[part,val .limit,if tag then val .answer else .vacant]

private def size_ {slots : Cells} (code : slots.object? i = some (.atom ())) :
    Adapter.Effect (env c tag) (.len n i) slots m :=
  ⟨true,slots.set! n (val .size),m,fun x => by
    have seen : liveAt ((env c tag x).slots slots) i = .ok (.byteView x.val.data) := (env c tag x).held code
    simp only [runOp,readLength,seen,bind,Except.bind,pure,Except.pure,Adapter.Env.put]
    rfl⟩

def reader (p : Checked) (c : Config) (tag : Option Bool) : Adapter.Reader (env c tag) p where
  compare := fun cmp a b => match tag,cmp,a,b with
    | some ok,.le,.ref .size,.ref .limit => some ⟨ok,fun x => x.property ok rfl⟩
    | _,_,_,_ => none
  calculate := fun op a b => match op,a,b with
    | .add,.ref .rows,.lit n =>
      if h : n = c.step then some ⟨.ref .next,fun _ => by rw [h]; rfl⟩ else none
    | .mul,.ref .size,.ref .next => some ⟨.ref .weight,fun _ => rfl⟩
    | .add,.ref .total,.ref .rows => some ⟨.ref .answer,fun _ => rfl⟩
    | _,_,_ => none
  primitive := fun op slots m => match op with
    | .len _ i => if h : slots.object? i = some (.atom ()) then some (size_ h) else none
    | other => Adapter.structured? (fun x : Sample tag => state c x.val) other slots m

end Vive.Core.Reference.Library.VisitLines.Score
