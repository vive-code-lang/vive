-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.IR

/-- A word contains equally sized unsigned fields in increasing bit order. -/
inductive LaneWidth where
  | b8 | b16 | b32
  deriving Repr, Inhabited, BEq

def LaneWidth.bits : LaneWidth → Nat
  | .b8 => 8 | .b16 => 16 | .b32 => 32

def LaneWidth.parse? : String → Option LaneWidth
  | "8" => some .b8 | "16" => some .b16 | "32" => some .b32
  | _ => none

def LaneWidth.ofBits? : Nat → Option LaneWidth
  | 8 => some .b8 | 16 => some .b16 | 32 => some .b32
  | _ => none

inductive LaneOp where
  | add | sub | mul | addSat | subSat | min | max | absdiff | avg | avgUp
  | shl | shr | splat | widenLo | widenHi | pack | sum | dot
  deriving Repr, Inhabited, BEq

def LaneOp.name : LaneOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul"
  | .addSat => "add_sat" | .subSat => "sub_sat"
  | .min => "min" | .max => "max" | .absdiff => "absdiff"
  | .avg => "avg" | .avgUp => "avg_up"
  | .shl => "shl" | .shr => "shr" | .splat => "splat"
  | .widenLo => "widen_lo" | .widenHi => "widen_hi" | .pack => "pack"
  | .sum => "reduce_add" | .dot => "dot"

def LaneOp.spelling (op : LaneOp) : String := "lane." ++ op.name

private def laneOps : List LaneOp := [.add,.sub,.mul,.addSat,.subSat,.min,.max,.absdiff,.avg,
  .avgUp,.shl,.shr,.splat,.widenLo,.widenHi,.pack,.sum,.dot]

private def laneNames := laneOps.map fun op => (op.spelling, op)

private def byName := Std.HashMap.ofList laneNames

def LaneOp.parse? (name : String) : Option LaneOp := byName[name]?

private theorem by_spelling (op : LaneOp) : LaneOp.parse? op.spelling = some op := by
  apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true _)
  · decide
  · apply List.mem_map.mpr
    exact ⟨op, by cases op <;> simp [laneOps], rfl⟩

theorem LaneOp.parse?_iff (name : String) (op : LaneOp) :
    LaneOp.parse? name = some op ↔ name = op.spelling := by
  constructor
  · intro found
    have hits : byName.contains name := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, ← LaneOp.parse?, found]
      rfl
    rw [byName, Std.HashMap.contains_ofList] at hits
    simp only [List.contains_iff_mem, laneNames, List.map_map, List.mem_map] at hits
    obtain ⟨o, _, key⟩ := hits
    change o.spelling = name at key
    subst name
    rw [by_spelling] at found
    cases found
    rfl
  · rintro rfl
    exact by_spelling op

def LaneOp.unary : LaneOp → Bool
  | .splat | .widenLo | .widenHi | .sum => true
  | _ => false

structure LaneArgs (α : Type) where
  width : LaneWidth
  left : α
  right : α

/-- Extract the width and the ordered data operands of a packed call.
    The static width is last. Unary operations use zero as their second
    binary operand in the allocated graph. -/
def LaneOp.arguments (op : LaneOp) (args : List α) (zero : α) (width? : α → Option LaneWidth) :
    Except String (LaneArgs α) := do
  let (a, b, bits) ← match op.unary, args with
    | true, [a, bits] => pure (a, zero, bits)
    | false, [a, b, bits] => pure (a, b, bits)
    | _, _ => throw s!"wrong operand count for {op.spelling}"
  let some width := width? bits | throw "expected a static lane width of 8, 16 or 32"
  return ⟨width, a, b⟩

/-- The element width describes the narrow side of both widening and packing.
    Reduction sums use the whole wrapping word, including every product bit. -/
def LaneOp.eval (op : LaneOp) (width : LaneWidth) (a b : UInt64) : UInt64 := Id.run do
  let bits := width.bits
  let count := 64 / bits
  let mask := (1 <<< bits.toUInt64) - 1
  let field := fun (x : UInt64) (i : Nat) => (x >>> (i * bits).toUInt64) &&& mask
  let mut result := 0
  for i in [:count] do
    let x := field a i
    let y := field b i
    let v := match op with
      | .add => x + y | .sub => x - y | .mul => x * y
      | .addSat => Min.min mask (x + y)
      | .subSat => if x < y then 0 else x - y
      | .min => Min.min x y | .max => Max.max x y
      | .absdiff => if x < y then y - x else x - y
      | .avg => (x + y) >>> 1 | .avgUp => (x + y + 1) >>> 1
      | .shl => x <<< (b % bits.toUInt64) | .shr => x >>> (b % bits.toUInt64)
      | .splat => a
      | .widenLo => if i % 2 == 0 then field a (i / 2) else 0
      | .widenHi => if i % 2 == 0 then field a ((i + count) / 2) else 0
      | .pack => if i < count / 2 then field a (2*i) else field b (2*i-count)
      | .sum => x | .dot => x * y
    if op == .sum || op == .dot then result := result + v
    else result := result ||| ((v &&& mask) <<< (i * bits).toUInt64)
  return result

end Vive.Core.IR
