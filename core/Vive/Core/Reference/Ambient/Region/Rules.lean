-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Facts

/-!
# Ordinary instructions of a read-only reduction

A rule names one Core operation, the facts it consumes and its
single slot update. The prelude initializes the sum and index.
Before each numerical request all stream reads and bitcasts run
in source order. The reply is transferred to the accumulator,
its temporary slots are dropped and the counter advances.
-/

namespace Vive.Core.Reference.Ambient.Region

inductive Rule where
  | seed
  | init
  | alias (dst src : Nat) (counter : Bool)
  | offset (s : Lane)
  | load (s : Lane)
  | decode (s : Lane)
  | transfer
  | drop (s : Lane)
  | clear
  | increment
  | publish

def Plan.seedOp (d : Plan) : ScalarInstr :=
  match d.seed with
  | .scalar i => .copy i
  | .bits a => .fromBits d.p a

def Rule.op (d : Plan) : Rule → Op
  | .seed => .scalar d.accumulator d.seedOp
  | .init => .set d.counter d.initial
  | .alias dest src _ => .set dest (.reg src)
  | .offset s => .bin .mul s.offset (.reg d.counter) (.lit s.layout.bytes.toUInt64)
  | .load s => .byteLoad s.raw s.view (.reg s.offset) s.layout
  | .decode s => .scalar s.value (.fromBits d.p (.reg s.raw))
  | .transfer => .scalar d.accumulator (.copy d.next)
  | .drop s => .drop s.value
  | .clear => .drop d.next
  | .increment => .bin .add d.counter (.reg d.counter) (.lit 1)
  | .publish => .scalar d.output (if d.typed then .copy d.accumulator else .bits d.p d.accumulator)

def integer : Arg → Facts
  | .lit _ => []
  | .reg i => [(i,.word i)]

def Seed.req : Seed → Facts
  | .scalar i => [(i,.scalar i)]
  | .bits src => integer src

def Rule.needs (d : Plan) : Rule → Facts
  | .seed => d.seed.req
  | .init => integer d.initial
  | .alias _ src counter => [(src,if counter then .index else .word src)]
  | .offset _ | .increment => [(d.counter,.index)]
  | .load s => [(s.view,.view s.view),(s.offset,.offset s.layout)]
  | .decode s => [(s.raw,.raw s)]
  | .transfer | .clear => [(d.next,.sum)]
  | .drop s => [(s.value,.sample s)]
  | .publish => [(d.accumulator,.sum)]

def Rule.write (d : Plan) : Rule → Name
  | .seed | .transfer => (d.accumulator,.sum)
  | .init => (d.counter,.index)
  | .alias dst src counter => (dst,if counter then .index else .word src)
  | .offset s => (s.offset,.offset s.layout)
  | .load s => (s.raw,.raw s)
  | .decode s => (s.value,.sample s)
  | .drop s => (s.value,.vacant)
  | .clear => (d.next,.vacant)
  | .increment => (d.counter,.advance)
  | .publish => (d.output,.published)

def Rule.ready (ctx : Point d) : Rule → Prop
  | .seed => d.seedFits ctx.x ∧ ctx.value = ctx.x.seed d.p d.seed
  | .init => ctx.i = ctx.x.word d.initial
  | .load s | .decode s => s.fits d.p ctx.x ctx.i
  | _ => True

def Plan.read (d : Plan) : List Rule :=
  d.lanes.flatMap (fun s => [.offset s,.load s]) ++ d.lanes.map Rule.decode

def Plan.commit (d : Plan) : List Rule :=
  .transfer :: d.lanes.map Rule.drop ++ [.clear,.increment]

end Vive.Core.Reference.Ambient.Region
