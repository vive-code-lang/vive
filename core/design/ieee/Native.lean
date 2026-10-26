import Source

/-! Lower a checked scalar region to native C scalars. Only the external
    interchange carries raw words. A public refusal never writes its output. -/
namespace Vive.IEEE.Scalar

private def suffix : Precision → String | .binary32 => "32" | .binary64 => "64"
private def ctype : Kind → String
  | .word => "uint64_t" | .fp .binary32 => "float" | .fp .binary64 => "double"

private def toRaw : Kind → String → String
  | .word, x => x
  | .fp p, x => "bits" ++ suffix p ++ "(" ++ x ++ ")"

private def fromRaw : Kind → String → String
  | .word, x => x
  | .fp p, x => "as" ++ suffix p ++ "(" ++ x ++ ")"

private def localName (count depth : Nat) := s!"v{count - 1 - depth}"

private def Operand.c {Γ : List Kind} : Operand Γ t → String
  | .register r => localName Γ.length r.depth
  | .literal n => s!"UINT64_C({n})"

private def expression : Operation ts t → Arguments Γ ts → String
  | .subWord, .cons a (.cons b .nil) => a.c ++ " - " ++ b.c
  | .fromBits p, .cons a .nil => fromRaw (.fp p) a.c
  | .bits p, .cons a .nil => toRaw (.fp p) a.c
  | .ofWord p, .cons a .nil => "(" ++ ctype (.fp p) ++ ")" ++ a.c
  | .convert _ p, .cons a .nil => "(" ++ ctype (.fp p) ++ ")" ++ a.c
  | .neg p, .cons a .nil =>
    fromRaw (.fp p) ("(" ++ toRaw (.fp p) a.c ++ s!" ^ UINT64_C({2^(p.width-1)}))")
  | .binary _ op, .cons a (.cons b .nil) =>
    let token := match op with | .add => " + " | .sub => " - " | .mul => " * " | .div => " / "
    a.c ++ token ++ b.c
  | .fma p, .cons a (.cons b (.cons d .nil)) =>
    (if p == .binary32 then "fmaf" else "fma") ++ "(" ++ a.c ++ ", " ++ b.c ++ ", " ++ d.c ++ ")"

private def checkWidth (x : String) := "  if (" ++ x ++ " > UINT32_MAX) return 0;\n"

private def guardFor : Operation ts t → Arguments Γ ts → String
  | .fromBits .binary32, .cons a .nil => checkWidth a.c
  | _, _ => ""

private def emitBody {Γ : List Kind} {t : Kind} : Code Γ t → String
  | .result r =>
    "  *out = " ++ toRaw t (localName Γ.length r.depth) ++ ";\n  return 1;\n"
  | .guard cmp lhs rhs rest =>
    let token := match cmp with | .eq => " == " | .lt => " < " | .le => " <= "
    "  if (!(" ++ lhs.c ++ token ++ rhs.c ++ ")) return 0;\n" ++ emitBody rest
  | .bind (out := u) op args rest =>
    guardFor op args ++ "  " ++ ctype u ++ s!" v{Γ.length} = " ++ expression op args ++ ";\n" ++ emitBody rest

private def emitProc (p : Procedure) (index : Nat) : String := Id.run do
  let args := p.inputs.zipIdx.map fun (_,i) => s!"uint64_t a{i}"
  let mut c := s!"int vive_scalar_{index}(" ++ String.intercalate ", " (args ++ ["uint64_t *out"]) ++ ") {\n"
  c := c ++ "  if (!vive_fp_admitted(NULL)) return 0;\n"
  for (kind,i) in p.inputs.zipIdx do
    let name := s!"a{i}"
    if kind == .fp .binary32 then c := c ++ checkWidth name
    c := c ++ "  " ++ ctype kind ++ " " ++ localName p.inputs.length i ++ " = " ++ fromRaw kind name ++ ";\n"
  return c ++ emitBody p.body ++ "}\n"

def emit (procs : List Procedure) : String :=
  "#include \"native_env.h\"\n\n" ++ String.intercalate "\n" (procs.zipIdx.map fun (p,i) => emitProc p i)

end Vive.IEEE.Scalar
