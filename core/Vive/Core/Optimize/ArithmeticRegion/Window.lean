-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.ArithmeticRegion.Leaves
import Vive.Core.Optimize.Loops.Iteration
import Vive.IEEE.Bits

namespace Vive.Core.Optimizer.ArithmeticRegion

inductive Limit where
  | extent (view bytes : Nat)
  | maximum (n : UInt64)
  deriving Inhabited

/-- The preflight checks a closed interval of word representations. For a
    signed 32-bit value, adding 2^31 modulo 2^64 moves its interval to zero. -/
structure Check where
  arg : Arg
  bound : Limit
  signed32 : Bool := false
  deriving Inhabited

structure Scale where
  index : Arg
  width : Nat
  deriving Inhabited

private def maxIndex (width : UInt64) := 0xffffffffffffffff / width

theorem maxIndex_exact (x w : UInt64) (pos : 0 < w.toNat) :
    x ≤ maxIndex w ↔ IR.Bin.mulHi.eval x w = 0 := by
  have hx := x.toNat_lt
  have hw := w.toNat_lt
  have bound := Nat.mul_le_mul (show x.toNat ≤ 2^64-1 by omega) (show w.toNat ≤ 2^64-1 by omega)
  have maxWord : (0xffffffffffffffff : UInt64).toNat = 2^64-1 := rfl
  simp only [maxIndex, IR.Bin.eval, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
    UInt64.toNat_zero, UInt64.toNat_div, maxWord, Nat.le_div_iff_mul_le pos]
  omega

private def productCheck (arg : Arg) (width : UInt64) : List Check :=
  if width ≤ 1 then [] else [{arg, bound := .maximum (maxIndex width)}]

private def checkWidth (payload : Array Nat) (arg : Arg) (bits : Nat) (signed32 := false) : List Check :=
  if bits == 64 then [] else
  match arg with
  | .reg i => if payload[i]! != 0 then [] else [⟨arg,.maximum (2^bits - 1).toUInt64,signed32⟩]
  | .lit _ => [⟨arg,.maximum (2^bits - 1).toUInt64,signed32⟩]

/-- Admission has already proved the widths of loaded sample payloads.
    Remaining obligations mention only geometry, available before any effects. -/
def checksFor (payload : Array Nat) (ins : Instr) (scale : Option Scale) (leaf : Option Leaf) : List Check :=
  match ins with
  | .step (.bin .mulHi _ x (.lit width)) .. => productCheck x width
  | .step (.bin ..) .. => scale.toList.flatMap fun s => productCheck s.index s.width.toUInt64
  | .step (.byteLoad _ view idx layout) .. => [{arg := idx, bound := .extent view layout.bytes}]
  | .step (.byteStore view idx a layout) .. =>
    {arg := idx, bound := .extent view layout.bytes} :: checkWidth payload a (8*layout.bytes)
  | .step (.scalar _ (.fromBits prec a)) .. => checkWidth payload a prec.width
  | .step (.call _ _ args []) .. => (leaf.get!.integerOperands args).flatMap fun (i,k) =>
    match k with
    | .i32 => checkWidth payload (.reg i) 32 true
    | .u32 => checkWidth payload (.reg i) 32
    | _ => []
  | _ => []

structure Progression where
  arg : Arg
  stride : UInt64
  signed32 : Bool

structure Window where
  limit : Arg
  checks : Std.HashMap Nat (List Progression)

private abbrev Slopes := Std.HashMap Nat (Option UInt64)

private def slope (env : Slopes) : Arg → Option UInt64
  | .lit _ => some 0
  | .reg i => env.getD i (some 0)

private def combine (env : Slopes) (op : Bin) (a b : Arg) : Option UInt64 := do
  let x ← slope env a
  let y ← slope env b
  if x == 0 && y == 0 then return 0
  match op,a,b with
  | .add,_,_ => return x + y
  | .sub,_,_ => return x - y
  | .mul,.lit n,_ => return n * y
  | .mul,_,.lit n => return x * n
  | .shl,_,.lit n => return x <<< (n &&& 63)
  | _,_,_ => none

/-- Model one shape lap. When a word is read before assignment, changing it
    would create another recurrence. Only the trip counter can be advanced
    directly to its final lap. -/
private def shapeWrite (payload : Array Nat) (env : Slopes) : Instr → Option (Nat × List Arg × Option UInt64)
  | .step (.bin op d a b) .. => some (d,[a,b],combine env op a b)
  | .step (.set d a) .. => some (d,[a],slope env a)
  | .step (.move s d) .. | .step (.scalar d (.copy s)) .. =>
    if payload[s]! != 0 then none else some (d,[.reg s],slope env (.reg s))
  | .step (.len d _) .. => some (d,[],some 0)
  | _ => none

private def observe (env : Slopes) (live : Std.HashSet Nat) : Arg → Std.HashSet Nat
  | .reg i => if env.contains i then live else live.insert i
  | .lit _ => live

/-- A shape predicate is x ≤ b for a modular progression of words with
    constant increment d. If b + d < 2^64, a valid step cannot wrap. Thus
    all laps pass iff last ≤ b and (laps-1)*d ≤ last. Division encodes the
    latter test without overflow. The bound on d is necessary for equivalence:
    a spurious failure would change contraction by using the scalar fallback. -/
private def Limit.maxStride : Limit → UInt64
  | .extent _ width => width.toUInt64
  | .maximum bound => 0xffffffffffffffff - bound

def Window.ofTrip? (p : CheckedProc) (payload : Array Nat) (slots : Array Slot)
    (checks : Array (List Check)) (trip : Loops.Trip) (counter : Nat) (body : Array Nat) : Option Window := do
  guard (trip.counter == counter && trip.step == 1)
  let (limit,_) ← trip.distance?
  let mut env : Slopes := ({} : Slopes).insert counter (some 1)
  let mut live := observe env {} limit
  let mut progress := {}
  for pc in body do
    let mut required := []
    for condition in checks[pc]! do
      live := observe env live condition.arg
      let stride ← slope env condition.arg
      guard (stride ≤ condition.bound.maxStride)
      if stride != 0 then required := (⟨condition.arg,stride,condition.signed32⟩ : Progression) :: required
    if !required.isEmpty then progress := progress.insert pc required
    if let some (d,args,step) := shapeWrite payload env p.code[pc]! then
      if slots[d]!.ty == .word then
        live := args.foldl (observe env) live
        guard (!live.contains d)
        env := env.insert d step
  return ⟨limit,progress⟩

end Vive.Core.Optimizer.ArithmeticRegion
