-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.TextView.String
import Vive.Core.Reference.Library.PackedKey.Borrow.Read

namespace Vive.Core.Reference.Library.PackedKey.TextView
open Adapter
structure Request where
  text : StringBytes
  table : OwnerMap.Table Key
  valid : OwnerMap.Table.Valid table
  sized : ∀ y∈table.entries,y.key.sized
  read : Probe.Pair → Value

def Request.lookup (x : Request) : Probe.Input := ⟨x.text.query,x.table,x.valid,x.sized,x.read⟩
def found (x : Request) := x.lookup.answer.isSome
abbrev Input := Sample found

def spec (x : Request) :=
  let c := Borrow.spec .get x.lookup
  let text := some (Value.reference x.text.owner)
  {c with args:=c.args.set! 1 text,out:=c.out.set! 1 text}

inductive Obj where | map | text | slice | view | result deriving DecidableEq
def env (b : Bool) (x : Input b) : Env Unit Obj where
  scalar _ := 0
  object
    | .map => .reference x.val.lookup.owner
    | .text => .reference x.val.text.owner
    | .slice => x.val.text.slice
    | .view => .byteView x.val.text.view
    | .result => .reference (x.val.read (Borrow.pair x.val.lookup))
  policy := x.val.text.policy
  memory _ := x.val.text.mem
  units := x.val.lookup.work

def row (key : Obj) (hit : Bool) : Template Unit Obj :=
  #[.object .map,.object key,if hit then .object .result else .vacant]
def pattern (key : Obj) (b : Bool) : Pattern Unit Obj :=
  ⟨row key false,b,row key b,0⟩

theorem byteCall (x : Input b) : Borrow.spec .get x.val.lookup=(pattern .view b).eval (env b x) := by
  unfold Borrow.spec
  have pick := Borrow.pick ⟨x.val.lookup,x.property⟩
  dsimp only at pick
  rw [pick];cases b <;>rfl

theorem meaning (b : Bool) (x : Input b) : (pattern .text b).eval (env b x)=spec x.val := by
  unfold spec;rw [byteCall x];cases b <;>rfl
end Vive.Core.Reference.Library.PackedKey.TextView
