-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Header.Scope
import Vive.IEEE.Ambient.Half

/-!
# Feature and representation bindings in the active binary16 header

The compiler supplies its optional binary16 precision and exponent
macros. Selection starts in the main IEEE header and follows its
actual inclusion of the half header. A verified binding contains
the strict scope pragmas and native scope transitions, the enabled
feature macro and, when enabled, the representation copies and
two-byte size assertion. The C model uses the union fields. The
C++ model uses the compiler's bit-cast builtin.

The resulting service is available exactly when the compiler reports
eleven significant digits and maximum exponent sixteen. The compiler
and target implement the declared IEEE formats and cast policy.
-/

namespace Vive.C.Floating.Header.Half

open Vive.IEEE.Ambient.Half (Convert Backend)

structure Compiler where
  mantissa : Option Nat := none
  maxExponent : Option Nat := none
  cxx : Bool := false
  deriving Repr

def Compiler.supported (c : Compiler) := c.mantissa == some 11 && c.maxExponent == some 16

def Compiler.defines (c : Compiler) : Defines :=
  c.mantissa.toList.map (fun m => ("__FLT16_MANT_DIG__",toString m)) ++
  c.maxExponent.toList.map (fun e => ("__FLT16_MAX_EXP__",toString e)) ++
  if c.cxx then [("__cplusplus","1")] else []

def headers (p : Profile) (c : Compiler) (main half : String) : Option (Source × Source) := do
  let h ← selectFrom p (c.defines ++ p.predefined) main
  let defs ← h.includes.lookup "\"ieee_half.h\""
  let s ← selectFrom p defs half
  return (h,s)

inductive Method where
  | missing | union | builtin
  deriving DecidableEq, Repr

def Compiler.expected (c : Compiler) :=
  if c.supported then if c.cxx then Method.builtin else Method.union else Method.missing

def macroValue (s : Source) (name : String) := (s.macros.lookup name).map String.trim

def method (s : Source) : Option Method := do
  match ← macroValue s "VV_IEEE_HAS_BINARY16" with
  | "0" => some .missing
  | "1" =>
    let load ← macroValue s "vv_ieee_f16"
    let bits ← macroValue s "vv_ieee_bits16"
    guard (s.lines.contains "VV_IEEE_ASSERT(sizeof(_Float16) == 2, \"Vive binary16 interchange\");")
    if load == "(bits) __builtin_bit_cast(_Float16, (uint16_t)(bits))" &&
        bits == "(number) __builtin_bit_cast(uint16_t, (_Float16)(number))" then return .builtin
    guard (s.lines.contains "typedef union { _Float16 value; uint16_t encoding; } vv_ieee_binary16;")
    guard (load == "(bits) ((vv_ieee_binary16){.encoding = (uint16_t)(bits)}.value)" &&
      bits == "(number) ((vv_ieee_binary16){.value = (number)}.encoding)")
    return .union
  | _ => none

def read (p : Profile) (c : Compiler) (main half : String) : Option Method := do
  let (h,s) ← headers p c main half
  guard (Source.pragmas h == some p.controls)
  guard (macroValue h "VV_IEEE_NATIVE_BEGIN" == some "VV_IEEE_STRICT_END" &&
    macroValue h "VV_IEEE_NATIVE_END" == some "VV_IEEE_STRICT_BEGIN")
  guard (macroValue s "VV_IEEE_ASSERT" == some (if c.cxx then "static_assert" else "_Static_assert"))
  method s

structure Binding (p : Profile) (c : Compiler) (main half : String) where
  method : Method
  active : read p c main half = some method
  expected : method = c.expected

def inspect? (p : Profile) (c : Compiler) (main half : String) : Option (Binding p c main half) := do
  let ⟨m,parsed⟩ ← (read p c main half).attach
  if h : m = c.expected then return ⟨m,parsed,h⟩ else none

def Binding.backend (b : Binding p c main half) (cast : Convert σ) : Backend σ :=
  if b.method = .missing then none else some cast

theorem Binding.available (b : Binding p c main half) (cast : Convert σ) :
    b.backend cast = if c.mantissa = some 11 ∧ c.maxExponent = some 16 then some cast else none := by
  unfold backend
  rw [b.expected]
  unfold Compiler.expected Compiler.supported
  by_cases m : c.mantissa = some 11 <;> by_cases e : c.maxExponent = some 16 <;> cases c.cxx <;> simp [m,e]

end Vive.C.Floating.Header.Half
