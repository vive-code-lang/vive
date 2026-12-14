-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Probe.Model
import Vive.Core.Reference.Library.MapProbe.Borrow

namespace Vive.Core.Reference.Library.PackedKey.Borrow
open Adapter
abbrev Kind := MapProbe.Borrow.Query
abbrev Request := Probe.Input
def source (q : Kind) (x : Request) : Request :=
  {x with read:=if q=MapProbe.Borrow.Query.copy then WordMap.wordValue (K:=Key) else x.read}
def spec (q : Kind) (x : Request) :=
  let a := source q x
  MapProbe.Borrow.call q (.reference a.owner) (.byteView x.r.view)
    (x.answer.map (OwnerMap.Pair.fields a.read)) x.r.policy x.r.mem x.work

inductive Data where | cells | query | key | value deriving DecidableEq
inductive Mark where | hash | mask | cursor | stored | value deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
def found (x : Request) := x.answer.isSome
abbrev Input := Sample found
def pair (x : Request) := x.answer.getD ⟨x.key,0⟩
theorem pick (x : Input b) : x.val.answer=if b then some (pair x.val) else none := by
  have h : x.val.answer.isSome=b := x.property
  unfold pair;cases e:x.val.answer <;>simp_all

def env (q : Kind) (b : Bool) (x : Input b) : Env Mark Data where
  scalar
    | .hash => ContentKey.digest x.val.key
    | .mask => WordMap.mask x.val.table.width
    | .cursor => x.val.search.cursor.toUInt64
    | .stored => ContentKey.digest (pair x.val).key
    | .value => (pair x.val).value
  object
    | .cells => x.val.table.storage (source q x.val).read
    | .query => .byteView x.val.r.view
    | .key => ContentKey.stored (pair x.val).key
    | .value => x.val.read (pair x.val)
  policy := x.val.r.policy
  memory _ := x.val.r.mem
  units := x.val.work

abbrev world (q : Kind) (b : Bool) := World.structured (env q b)
def value (q : Kind) : Part := if q=.copy then .word (.ref .value) else .atom .value
def bytes : Slot := .object (.atom .query)
def pattern (q : Kind) (b : Bool) : Pattern Mark Part :=
  let table : Part := .tuple [.atom .cells,.word (.ref .mask)]
  let r := MapProbe.Borrow.pattern q b table (.atom .query) (.atom .key) (value q)
  {r with args:=r.args.set! 1 bytes,out:=r.out.set! 1 bytes}

theorem meaning (q : Kind) (b : Bool) (x : Input b) :
    (pattern q b).eval (world q b x)=spec q x.val := by
  unfold spec;rw [pick x];cases q <;> cases b <;>rfl

end Vive.Core.Reference.Library.PackedKey.Borrow
