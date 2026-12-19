-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Borrow

/-! Batch lookup lends the whole occupied bucket with its physical
    position. The same probe implements the borrowed pair query. -/
namespace Vive.Core.Reference.Library.WordMap.Borrow
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def Request.slot (x : Request K) := (x.table.cursor x.key).toUInt64
def Request.bucket (x : Request K) := (Pair.mk x.key (x.hit.getD 0)).record x.read

def locate (x : Request K) : Call :=
  let c := spec .pair x
  {c with out := if x.hit.isSome then
    (c.args.set! 2 (word x.slot)).set! 3 (some (.reference x.bucket)) else c.args}

private def locateOut (p : Pattern Mark (Payload Mark Data)) (hit : Bool) : Pattern Mark (Payload Mark Data) :=
  let bucket := Payload.tuple [.word (.ref .hash),.atom .key,.atom .value]
  {p with out := if hit then (p.args.set! 2 (.word (.ref .cursor))).set! 3 (.object (.ref bucket)) else p.args}

def locator [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) :
    Cases (locate (K:=K)) (Option Bool) Mark (Payload Mark Data) p :=
  let c := paths (K:=K) .pair p
  ⟨c.all,c.covers,c.classify,c.world,fun h => locateOut (c.pattern h) (h.getD false),fun h x => by
    have is_ : x.val.hit.isSome=h.getD false := by
      have proof := congrArg Call.ok (c.meaning h x)
      change h.getD false=(x.val.hit.map _).isSome at proof
      simpa only [Option.isSome_map'] using proof.symm
    simp only [locate,locateOut,is_,Pattern.eval,←c.meaning h x]
    cases h.getD false <;> rfl,c.reader⟩
end Vive.Core.Reference.Library.WordMap.Borrow
