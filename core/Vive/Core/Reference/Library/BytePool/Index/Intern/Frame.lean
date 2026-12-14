-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.State

namespace Vive.Core.Reference.Library.BytePool.Index.Intern
open WordMap Adapter

inductive Mark where | mask | newMask | pos | dest | ordinal | count | raw | hash deriving DecidableEq
inductive Data where | cells | resized | written | pool | updated | value | query deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Template Mark Part

def env (cached : Bool) (s : Phase) (a : State s) : Env Mark Data :=
  let x := a.x
  {scalar
    | .mask => mask x.t.width
    | .newMask => mask x.write.next.width
    | .pos => x.toRequest.probe.search.cursor.toUInt64
    | .dest => (x.write.next.cursor x.toRequest.key).toUInt64
    | .ordinal => x.write.old
    | .count => x.id_
    | .raw => x.toRequest.key.raw
    | .hash => KeyForm.hash x.toRequest.key
   object
    | .cells => x.t.backing fields
    | .resized => x.write.next.backing fields
    | .written => x.write.written.backing fields
    | .pool => x.pool.record
    | .updated => x.append.result.record
    | .value => x.value
    | .query => .byteView x.r.view
   memory
    | 0 => x.r.mem
    | 1 => x.write.allocation.mem
    | _ => x.append.reserve.memory
   policy:=x.r.policy,units:=x.work cached}

abbrev world (cached : Bool) (s : Phase) := World.structured (env cached s)
def scalar (v : Mark) : Slot := .word (.ref v)
def atom (v : Data) : Slot := .object (.atom v)
def loan (v : Part) : Slot := .object (.ref v)
def index (d : Data) (m : Mark) : Slot := .object (.tuple [.atom d,.word (.ref m)])
def row (v : Mark) : Part := .tuple [.word (.ref .hash),.word (.ref v)]
def unused (hit : Bool) : Slot :=
  .object (.tuple (if hit then [.word (.lit 1),.atom .value] else [.word (.lit 0)]))
def slots (cached : Bool) (i p v selected rest : Slot) : Frame :=
  if cached then #[i,p,atom .query,scalar .raw,v,selected,rest]
  else #[i,p,atom .query,v,selected,rest]

def pattern (cached : Bool) (s : Phase) : Pattern Mark Part :=
  let original := index .cells .mask
  let next := if s.hit then original else index (if s.publish then .written else .resized) .newMask
  let rows := atom (if s.placed then .updated else .pool)
  let ordinal := scalar (if s.hit then .ordinal else .count)
  let out := if s.ok then slots cached next rows .vacant ordinal (unused s.hit)
    else slots cached next rows (atom .value) .vacant .vacant
  ⟨slots cached original (atom .pool) (atom .value) .vacant .vacant,s.ok,out,
   if s.hit then 0 else if s.placed then 2 else 1⟩

theorem meaning (cached : Bool) (s : Phase) (a : State s) :
    (pattern cached s).eval (world cached s a)=a.x.spec cached := by
  unfold Input.spec Input.table Input.rows Input.memory Input.ordinal Input.spare
  rw [a.ok,a.hit,a.placed,a.published]
  by_cases hit : s.hit
  · rw [(a.stays hit).1,(a.stays hit).2]
    simp only [Pattern.eval,pattern,Phase.ok,Phase.publish,Phase.placed,hit,Bool.not_true,
      Bool.and_false,Bool.false_and,Bool.true_or,Bool.false_eq_true,↓reduceIte]
    cases cached <;>rfl
  · have no := Bool.eq_false_iff.mpr hit
    have width : a.x.write.written.width=a.x.write.next.width := Table.add_width ..
    simp only [Pattern.eval,pattern,Phase.ok,no,Bool.false_eq_true,Bool.false_or,↓reduceIte]
    cases s.placed <;>cases s.publish <;>
      simp only [Bool.false_eq_true,↓reduceIte,Input.slots,packed,width] <;>cases cached <;>rfl

end Vive.Core.Reference.Library.BytePool.Index.Intern
