-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.SpanCopy.Model
import Vive.C.Views.Lanes.Shape

/-! The only lasting write in the prefix is to its cursor.
    Scratch objects may be reused for either address or the
    loaded byte while traversing the scalar path. -/
namespace Vive.C.Views.SpanCopy
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)

abbrev Plan.side (p : Plan) (edit : Bool) := if edit then p.target else p.source
abbrev Job.side (j : Job) (edit : Bool) := if edit then j.dst else j.src

structure Fields where
  cursor : Nat
  source : Nat
  target : Nat

abbrev Fields.side (f : Fields) (edit : Bool) := if edit then f.target else f.source

abbrev Safe (w : Worker) (p : Plan) (f : Fields) (i : Nat) :=
  i ≠ f.source ∧ i ≠ f.target ∧ p.start.away w.vars i ∧ p.target.base.away w.vars i ∧ p.window.limit.away w.vars i

abbrev FieldBindings (w : Worker) (p : Plan) (f : Fields) :=
  word? w.vars p.window.cursor = some f.cursor ∧ view? w.vars p.source.view = some f.source ∧
  view? w.vars p.target.view true = some f.target ∧ Safe w p f f.cursor

structure Template (w : Worker) (p : Plan) extends Fields where
  positions : FieldBindings w p toFields

def template (w : Worker) (p : Plan) : Option (Template w p) := do
  let f := Fields.mk (← word? w.vars p.window.cursor) (← view? w.vars p.source.view) (← view? w.vars p.target.view true)
  if valid : FieldBindings w p f then return ⟨f,valid⟩
  none

inductive Part where
  | address (dest : Bool)
  | sample
  deriving DecidableEq

abbrev Edits := List (Nat × Part)
def tag (stores : Edits) (key : Nat) : Option Part := (stores.lookup key)

abbrev privateSlot (f : Template w p) (idx : Nat) := idx ≠ f.cursor ∧ Safe w p f.toFields idx

abbrev binding (exactWidth : Bool) := if exactWidth then word? else C.Views.number?

abbrev Slot (f : Template w p) (dst : Place) (i : Nat) (exactWidth := true) :=
  binding exactWidth w.vars dst = some i ∧ privateSlot f i

def readTag (w : Worker) (written : Edits) (expr : Expr) (exactWidth := true) : Option Part := do
  let .load (.outer place) := expr | none
  tag written (← binding exactWidth w.vars place)

abbrev index (w : Worker) (p : Plan) (written : Edits) (dest : Bool) (e : Expr) :=
  (p.side dest).atIndex p.window.cursor e ∨ readTag w written e = some (.address dest)

abbrev byte (w : Worker) (written : Edits) (expr : Expr) :=
  readTag w written expr = some .sample ∨
  (match expr with | .cast .u64 e => readTag w written e false | _ => none) = some .sample

abbrev inside (t : Transfer) := Expr.binary .lt t.index (word (.field t.view "len"))
abbrev accesses (w : Worker) (p : Plan) (ed : Edits) (dest : Bool) (g : Option Expr) (t : Transfer) :=
  t.view = (p.side dest).view ∧ index w p ed dest t.index ∧ (g = none ∨ g = some (inside t))

abbrev below (p : Plan) := Expr.binary .lt (word p.window.cursor) p.window.limit.expr
abbrev equal (p : Plan) := Expr.binary .eq (word p.window.cursor) p.window.limit.expr
abbrev inc (p : Plan) := Expr.binary .add (word p.window.cursor) (number 1)

def findSlot (a : Template w p) (dst : Place) (exactWidth := true) : Option {i // Slot a dst i exactWidth} := do
  let i ← binding exactWidth w.vars dst
  if ok : Slot a dst i exactWidth then return ⟨i,ok⟩
  none

end Vive.C.Views.SpanCopy
