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
  | aliasRow (dst src : Nat)
  | beginRow (dest : Nat)
  | advanceRow (dest : Nat)
  | clearSum
  | takeBits (dst : Nat)
  | resultBits (dst : Nat)
  | headWord (slot : Nat) (s : Lane)
  | headValue (slot : Nat) (s : Lane)
  | dropHead (s : Lane)
  | rowOffset (row dst : Nat) (bytes : UInt64)
  | base (g : Grid)
  | position (g : Grid)
  | translate (t : IEEE.Ambient.Reduction.Translation)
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

def Lane.index (s : Lane) (counter : Nat) := match s.path with
  | .direct => counter
  | .row g => g.pos
  | .shifted t => t.dest

def Lane.location (s : Lane) := match s.path with
  | .direct => Atom.index
  | .row g => Atom.pos g
  | .shifted t => Atom.shifted t

def Rule.scale? (d : Plan) : Rule → Option (Nat × UInt64)
  | .offset s => some (s.index d.counter,s.layout.bytes.toUInt64)
  | .rowOffset row _ bytes => some (row,bytes)
  | _ => none

def Rule.op (d : Plan) : Rule → Op
  | .seed => .scalar d.accumulator d.seedOp
  | .init => .set d.counter d.initial
  | .alias dest src _ => .set dest (.reg src)
  | .aliasRow dst row => .set dst (.reg row)
  | .beginRow dst => .set dst (.lit 0)
  | .advanceRow dst => .bin .add dst (.reg dst) (.lit 1)
  | .clearSum => .drop d.accumulator
  | .resultBits dst => .scalar dst (.bits d.p d.next)
  | .headWord slot s => .byteLoad slot s.view (.lit 0) s.layout
  | .headValue slot _ => .scalar d.accumulator (.fromBits d.p (.reg slot))
  | .dropHead _ => .drop d.accumulator
  | .takeBits dst => .scalar dst (.bits d.p d.accumulator)
  | .rowOffset row dst bytes => .bin .mul dst (.reg row) (.lit bytes)
  | .base g => .bin .mul g.base (.reg g.row) (.reg g.cols)
  | .position g => .bin .add g.pos (.reg g.base) (.reg d.counter)
  | .translate t => .bin (if t.minus then .sub else .add) t.dest
      (.reg (if t.minus then d.counter else t.origin)) (.reg (if t.minus then t.origin else d.counter))
  | .offset s => .bin .mul s.offset (.reg (s.index d.counter)) (.lit s.layout.bytes.toUInt64)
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
  | .aliasRow _ row | .advanceRow row | .rowOffset row .. => [(row,.row)]
  | .resultBits _ => [(d.next,.sum)]
  | .headWord _ s => [(s.view,.view s.view)]
  | .headValue slot s => [(slot,.headBits s)]
  | .dropHead s => [(d.accumulator,.before s)]
  | .clearSum | .takeBits _ => [(d.accumulator,.sum)]
  | .beginRow _ => []
  | .base g => [(g.row,.row),(g.cols,.word g.cols)]
  | .position g => [(g.base,.base g),(d.counter,.index)]
  | .translate t => [(t.origin,.word t.origin),(d.counter,.index)]
  | .offset s => [(s.index d.counter,s.location)]
  | .increment => [(d.counter,.index)]
  | .load s => [(s.view,.view s.view),(s.offset,.offset s)]
  | .decode s => [(s.raw,.raw s)]
  | .transfer | .clear => [(d.next,.sum)]
  | .drop s => [(s.value,.sample s)]
  | .publish => [(d.accumulator,.sum)]

def Rule.write (d : Plan) : Rule → Name
  | .seed | .transfer => (d.accumulator,.sum)
  | .init => (d.counter,.index)
  | .alias dst src counter => (dst,if counter then .index else .word src)
  | .aliasRow dst _ | .beginRow dst => (dst,.row)
  | .advanceRow dst => (dst,.rowNext)
  | .clearSum => (d.accumulator,.vacant)
  | .headWord slot s => (slot,.headBits s)
  | .headValue .. => (d.accumulator,.sum)
  | .dropHead _ => (d.accumulator,.vacant)
  | .takeBits dst | .resultBits dst => (dst,.carrier)
  | .rowOffset _ dst bytes => (dst,.resultOffset bytes)
  | .base g => (g.base,.base g)
  | .position g => (g.pos,.pos g)
  | .translate t => (t.dest,.shifted t)
  | .offset s => (s.offset,.offset s)
  | .load s => (s.raw,.raw s)
  | .decode s => (s.value,.sample s)
  | .drop s => (s.value,.vacant)
  | .clear => (d.next,.vacant)
  | .increment => (d.counter,.advance)
  | .publish => (d.output,.published)

def Rule.ready (ctx : Point d) : Rule → Prop
  | .seed => d.seedFits ctx.x ∧ ctx.value = ctx.x.seed d.p d.seed
  | .beginRow _ => ctx.x.row = 0
  | .init => ctx.i = ctx.x.word d.initial
  | .headWord _ s => s.point ctx.x 0 = 0 ∧ s.layout.bytes ≤ (ctx.x.views s.view).length
  | .headValue _ s => (s.word ctx.x 0).toNat < 2^d.p.width ∧ ctx.value = IEEE.Ambient.bits d.p (s.word ctx.x 0)
  | .offset s | .load s | .decode s => s.fits d.p ctx.x ctx.i
  | .rowOffset _ _ bytes => ctx.x.row.toNat * bytes.toNat < 2^64
  | _ => True

def Lane.preflight (s : Lane) : List Rule :=
  match s.path with
  | .row g => [.base g,.position g,.offset s,.load s]
  | .shifted t => [.translate t,.offset s,.load s]
  | .direct => [.offset s,.load s]

def Plan.read (d : Plan) : List Rule :=
  d.lanes.flatMap Lane.preflight ++ d.lanes.map Rule.decode

def Plan.commit (d : Plan) : List Rule :=
  .transfer :: d.lanes.map Rule.drop ++ [.clear,.increment]

def Rule.accesses : Rule → Bool
  | .headWord .. | .load .. => true
  | _ => false

end Vive.Core.Reference.Ambient.Region
