-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Parser
import Vive.C.Objects.Arrays.Execution

namespace Vive.C.Objects.Locals
open Machine (Slots Datum Loan Frame Bases Code)

def patch (data : ByteArray) (off : Nat) (v : Bool) := data.set! off (if v then 1 else 0)

def flagBytes (s : Slots) (owner off : Nat) (value : Bool) : Option ByteArray := do
  let .inline data ← s[owner]?.join | none
  guard (off < data.size)
  return patch data off value

def Block.eval (vars : Machine.Vars) (s : Slots) (outer : List Slots) (base : Bases) (m : Memory) : Block → Option Frame
  | .sequence a => a.eval vars s outer base m
  | .flagField owner off val y => do write s m owner (.inline (← flagBytes s owner off val)) y
  | .flag dst val y => write s m dst (.number (if val then 1 else 0)) y
  | .build dst width ps y => do write s m dst (.inline (← assemble s ps (blank width))) y
  | .copy dst src width k y => do write s m dst (Locals.copy k (← src.locate s outer 0 width) width) y
  | .borrow dst src width y => do write s m dst (.loan (← src.locate s outer 0 width)) y
  | .cell dst src idx count width y n => do
    let j ← (Machine.env vars s base).word idx
    if j.toNat ≥ count then some ⟨n,s,m⟩ else write s m dst (.loan (← src.locate s outer (j.toNat*width) width)) y

theorem Block.heap {b : Block} (h : b.eval vars s outer base m = some f) : f.heap = m := by
  cases b with
  | sequence a => exact a.heap h
  | flag => exact write_kept h
  | copy | borrow | build | flagField =>
    obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp h
    exact write_kept put
  | cell =>
    obtain ⟨_,_,res⟩ := Option.bind_eq_some.mp h
    split at res
    · cases res; rfl
    · obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp res
      exact write_kept put

end Vive.C.Objects.Locals
