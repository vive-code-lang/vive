-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Preprocessor
import Vive.C.Floating.Control.Model

/-!
# Selecting the active definitions from the IEEE runtime header

The reader removes line splices and comments, then follows the
conditional directives used in the supplied header. Each definition
is recorded at its active branch, and each undefinition removes the
name. The selected ordinary lines and the function-like macros form
the input to the bitcast and square-root readers.

The profile describes predefined compiler features at the first
inclusion. The supplied header must be the one used by the C build.
External includes and the standard preprocessor determine the
surrounding environment. This reader models the header's Boolean
conditions and the declarations that implement its helpers.
-/

namespace Vive.C.Floating.Header

open Preprocessor (identifier)

structure Profile where
  clang : Bool := false
  gnu : Bool := false
  builtinQuery : Bool := false
  bitCast : Bool := false
  elementSqrt : Bool := false
  noErrno : Bool := false
  fastMath : Bool := false
  finiteOnly : Option Bool := none
  target : Control.Target := .other
  deriving Repr

abbrev Defines := Preprocessor.Defines
abbrev Source := Preprocessor.Source

private def Profile.predefined (p : Profile) : Defines :=
  let flags := [("__clang__", p.clang), ("__GNUC__", p.gnu), ("__has_builtin", p.builtinQuery),
    ("__NO_MATH_ERRNO__", p.noErrno), ("__FAST_MATH__", p.fastMath)]
  let present := p.target.defines ++ (flags.filter Prod.snd).map (fun (name, _) => (name, "1"))
  match p.finiteOnly with
  | none => present
  | some val => ("__FINITE_MATH_ONLY__", if val then "1" else "0") :: present

private def Profile.builtin (p : Profile) : String → Bool
  | "__builtin_bit_cast" => p.bitCast
  | "__builtin_elementwise_sqrt" => p.elementSqrt
  | _ => false

private def ordinary (defs : Defines) (line : String) : Option String := do
  let (mark, tail) := identifier line
  if mark == "VV_IEEE_BITCAST" then do
    let body ← defs.lookup mark
    guard (body.trim == "static inline" || body.trim == "static inline __attribute__((always_inline))")
    pure ("static inline" ++ tail)
  else pure line

def selectFrom (p : Profile) (defines : Defines) (header : String) : Option Source :=
  let builtin := fun name => if p.builtinQuery then some (p.builtin name) else none
  Preprocessor.selectFrom {builtin,ordinary} defines header

def select (p : Profile) (header : String) : Option Source := selectFrom p p.predefined header

end Vive.C.Floating.Header
