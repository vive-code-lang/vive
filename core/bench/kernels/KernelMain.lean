import Vive.Kernel
import Vive.Shape

namespace Vive.Kernel

private def Word.toC : Word → String
  | .load slot => s!"v{slot}[i]"
  | .arg slot => s!"a{slot}"
  | .add a b => "(" ++ a.toC ++ " + " ++ b.toC ++ ")"
  | .mul a b => "(" ++ a.toC ++ " * " ++ b.toC ++ ")"

/-- C11 rendering for the target measured in bench/. On this ABI uint32_t is
    unsigned int. Genuine live initialized uint32_t arrays, pointer provenance,
    aligned native bounds, and the caller's read/write grants are FFI premises.
    The Lean refinement above covers the loop IR, not the C toolchain. -/
def emit (name : String) (body : Lane r s) : String :=
  let inputs := (List.range r).map fun i => s!"const uint32_t *restrict v{i + 1}"
  let args := (List.range s).map fun i => s!"uint32_t a{i}"
  let params := ["uint32_t *restrict v0"] ++ inputs ++ ["size_t n"] ++ args
  "void " ++ name ++ "(" ++ String.intercalate ", " params ++ ") {\n" ++
  "  for (size_t i = 0; i < n; ++i) v0[i] = " ++ body.lower.toC ++ ";\n}\n"

def translationUnit : String :=
  "#include <stddef.h>\n#include <stdint.h>\n\n" ++
  emit "vive_affine" affine ++ "\n" ++ emit "vive_axpy" axpy

end Vive.Kernel

namespace Vive.Shape

private def symbol (factor : Nat) : String := s!"vive_q{factor}"

private def function (factor : Nat) : String :=
  let expr := if factor = 1 then "n" else s!"n * (size_t){factor}"
  "static size_t " ++ symbol factor ++ "(const void *p, size_t n) {\n" ++
  "  (void)p;\n  return " ++ expr ++ ";\n}\n"

/-- Export the entire instantiation table so an external caller can reach each
    entry. Bodies with the same erased operation share one implementation. -/
def translationUnit (q : Query) (lastIndex : Nat) : String :=
  let keys := (List.range (lastIndex + 1)).map fun i => q.lower ⟨i, i + 1⟩
  let functions := String.intercalate "\n" (keys.eraseDups.map function)
  "#include <stddef.h>\n\ntypedef size_t (*vive_size_query)(const void *, size_t);\n\n" ++
  functions ++ "\nvive_size_query const vive_table[] = {\n  " ++
  String.intercalate ", " (keys.map symbol) ++ "\n};\n"

end Vive.Shape

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.print Vive.Kernel.translationUnit
  | ["family", op, count] =>
    let query := match op with
      | "length" => some Vive.Shape.Query.length
      | "bytes" => some Vive.Shape.Query.bytes
      | _ => none
    if let (some q, some (n + 1)) := (query, count.toNat?) then
      IO.print (Vive.Shape.translationUnit q n)
    else
      IO.eprintln "expected family <length|bytes> <positive count>"
      return 1
  | _ =>
    IO.eprintln "usage: kernelC [family <length|bytes> <positive count>]"
    return 1
  return 0
