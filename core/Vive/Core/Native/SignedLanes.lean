-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.C.Word

namespace Vive.Core.Native.SignedLanes

open Loops.Lanes

def ranges? (plan : Plan p) : Option WordRanges := do
  guard (!plan.hasFloat && plan.fittedMap)
  let rs := plan.ranges.get
  guard (rs.facts.any fun r => UInt32.size ≤ r.upper && r.radius < 2^31)
  return rs

/-- Keep a sign-extended Core word in its low 32 bits. Reconstruct it at
    full-width observations using unsigned C arithmetic, including comparisons
    between a negative representative and an ordinary unsigned word. -/
def word (ranges : Option WordRanges) (i : Nat) : String :=
  let name := s!"lv{i}"
  if ranges.any (fun rs => (Value.term i).wordRep rs == .signed32) then
    s!"((uint64_t)({name} ^ UINT32_C(0x80000000)) - UINT64_C(0x80000000))"
  else name

private def low (s : Syntax) (plan : Plan p) : Value → String
  | .term k => s!"((uint32_t)lv{k})"
  | v => s!"((uint32_t)({s.value plan v}))"

/-- A sign-extended Int32 shifts to its sign for every Core count ≥ 32.
    Clamp the effective count before using the existing 32-bit signed helper. -/
private def shift32? (plan : Plan p) (node : Term) : Option (Value × UInt64) := do
  let .binary (.ashr .u64) a (.literal k) := node | none
  guard (plan.signed32 a)
  return (a,(min 31 (k.toNat % 64)).toUInt64)

def needsShift32 (plan : Plan p) : Bool :=
  (ranges? plan).isSome && plan.body.terms.any ((·.isSome) ∘ shift32? plan)

private def narrow? (s : Syntax) (plan : Plan p) (node : Term) : Option String := do
  let .binary op a b := node | none
  match op with
  | .add | .sub | .mul | .band | .bor | .xor =>
    return C.binary op (low s plan a) (low s plan b)
  | .ashr .u64 =>
    let (v,k) ← shift32? plan node
    return s.binary (.ashr .u32) (low s plan v) (s.word (.lit k))
  | _ => none

/-- Add, subtract, multiply and bit operations compute the same low bits
    at either width. An arithmetic shift additionally needs a signed input
    bound. Other operations consume their original full-width operands. -/
def bind (ranges : Option WordRanges) (s : Syntax) (plan : Plan p)
    (bounds : StoredWord.Bounds) (i : Nat) (node : Term) : String :=
  let bits := storageBits (StoredWord.decode bounds[i]!)
  let rep := ranges.elim .word fun rs => (Value.term i).wordRep rs
  let width := if rep == .signed32 then 32 else bits
  let expr := match if rep == .word then none else narrow? s plan node with
    | some short => short
    | none => s.expression plan bounds node
  s!"        const uint{width}_t lv{i} = {expr};"

end Vive.Core.Native.SignedLanes
