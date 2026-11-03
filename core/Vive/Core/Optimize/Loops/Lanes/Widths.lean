-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.Loops.Lanes

/-- A word has an unsigned upper bound and an integer representative modulo
    2^64 whose absolute value is at most `radius`. Small negative differences
    can therefore stay in narrow lanes without pretending subtraction is exact. -/
structure WordRange where
  upper : Nat
  radius : Nat
  deriving Inhabited

def WordRange.unsigned (n : Nat) : WordRange := ⟨n,n⟩

def Value.range (facts : Array WordRange) : Value → WordRange
  | .literal w => ⟨w.toNat,w.toBitVec.toInt.natAbs⟩
  | .input _ => .unsigned StoredWord.wordMax
  | .term k => facts[k]?.getD (.unsigned StoredWord.wordMax)

def WordRange.capped (upper radius : Nat) : WordRange := ⟨upper,min upper radius⟩

def Term.range (facts : Array WordRange) (upper : Nat) : Term → WordRange
  | .magnitude x => .unsigned (min upper (x.range facts).radius)
  | .select _ a b => .capped upper (max (a.range facts).radius (b.range facts).radius)
  | .binary .add a b | .binary .sub a b => .capped upper ((a.range facts).radius + (b.range facts).radius)
  | .binary .mul a b => .capped upper ((a.range facts).radius * (b.range facts).radius)
  | .binary .shl a (.literal k) => .capped upper ((a.range facts).radius * 2^(k.toNat%64))
  | .binary (.ashr .u64) a (.literal k) =>
    let r := (a.range facts).radius
    let shift := k.toNat % 64
    if r < 2^63 then .capped upper (if shift == 0 then r else r / 2^shift + 1) else .unsigned upper
  | _ => .unsigned upper

structure WordRanges where
  bounds : StoredWord.Bounds := #[]
  facts : Array WordRange := #[]
  deriving Inhabited

/-- How to recover the full Core word from a native lane. An unsigned upper
    bound wins when either extension would give the same value. -/
inductive WordRep where
  | unsigned32 | signed32 | word
  deriving BEq, Inhabited

def Value.wordRep (v : Value) (ranges : WordRanges) : WordRep :=
  let range := v.range ranges.facts
  if range.upper < UInt32.size then .unsigned32 else if range.radius < 2^31 then .signed32 else .word

def WordRanges.push (s : WordRanges) (term : Term) : WordRanges :=
  let upper := term.upperBound s.bounds
  ⟨s.bounds.push (StoredWord.encode upper), s.facts.push (term.range s.facts upper)⟩

def Body.wordRanges (body : Body) : WordRanges :=
  body.terms.foldl WordRanges.push {}

end Vive.Core.Loops.Lanes
