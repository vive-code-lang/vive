import Scalar

/-! Elaborate straight-line scalar procedures using the ordinary Values parser,
    slot declarations, word literals and comparisons. The two nominal stubs
    give this isolated proposal names in the existing parser's type catalog. -/
namespace Vive.IEEE.Scalar
open Vive.Values (Cmp Line Slot Proc Ty Result)

private abbrev Scope := List (String × Kind)
private def types (scope : Scope) := scope.map Prod.snd

private def kind : Ty → Result Kind
  | .word => pure .word
  | .named "f32" [] => pure (.fp .binary32)
  | .named "f64" [] => pure (.fp .binary64)
  | t => throw s!"unsupported scalar region type '{t.spelling}'"

private def named (name : String) (target : Kind) :
    (scope : Scope) → Result (Register (types scope) target)
  | [] => throw s!"'{name}' is unavailable"
  | (n,t) :: rest => do
    if n == name then
      if same : t = target then
        return same ▸ (show Register (types ((n,t)::rest)) t from .here)
      throw s!"'{name}' has {repr t}, expected {repr target}"
    return .next (← named name target rest)

private def operand (scope : Scope) (t : Kind) (name : String) : Result (Operand (types scope) t) := do
  if let some n ← Vive.Values.wordLiteral? name then
    if same : t = .word then
      return same.symm ▸ (Operand.literal (Γ := types scope) n)
    throw "a word literal needs an explicit floating-point conversion"
  return .register (← named name t scope)

private def arguments (scope : Scope) : (ts : List Kind) → List String → Result (Arguments (types scope) ts)
  | [], [] => pure .nil
  | t :: ts, x :: xs => do return .cons (← operand scope t x) (← arguments scope ts xs)
  | _, _ => throw "wrong number of scalar operands"

private def sourcePrecision (scope : Scope) (xs : List String) : Result Precision := do
  let [x] := xs | throw "expected one floating-point operand"
  let some (.fp p) := scope.lookup x | throw s!"expected live floating-point operand '{x}'"
  return p

private def operation (scope : Scope) (dest : Kind) (name : String) (xs : List String) :
    Result (Σ ts, Operation ts dest) := do
  match name, dest with
  | "sub", .word => return ⟨_, .subWord⟩
  | "fp.bits", .word => return ⟨_, .bits (← sourcePrecision scope xs)⟩
  | "fp.from_bits", .fp p => return ⟨_, .fromBits p⟩
  | "fp.of_word", .fp p => return ⟨_, .ofWord p⟩
  | "fp.convert", .fp q =>
    let p ← sourcePrecision scope xs
    if p == q then throw "fp.convert requires two different precisions"
    return ⟨_, .convert p q⟩
  | "fp.neg", .fp p => return ⟨_, .neg p⟩
  | "fp.add", .fp p => return ⟨_, .binary p .add⟩
  | "fp.sub", .fp p => return ⟨_, .binary p .sub⟩
  | "fp.mul", .fp p => return ⟨_, .binary p .mul⟩
  | "fp.div", .fp p => return ⟨_, .binary p .div⟩
  | "fp.fma", .fp p => return ⟨_, .fma p⟩
  | _, _ => throw s!"invalid scalar instruction or destination '{name}'"

private def comparison : String → Option Cmp
  | "eq" => some .eq | "lt" => some .lt | "le" => some .le | _ => none

private def body (decls : Scope) (out : String) (ret : Kind) :
    (scope : Scope) → List Line → Result (Code (types scope) ret)
  | _, [] => throw "missing return ok"
  | scope, ln :: rest => do
    let atLine {α} (action : Result α) := action.mapError (fun err => s!"{ln.location}: {err}")
    if ln.words == ["return", "ok"] then
      unless rest.isEmpty do throw s!"{ln.location}: return must finish the scalar region"
      return .result (← atLine (named out ret scope))
    if let [op, a, b, "?"] := ln.words then
      if let some cmp := comparison op then
        return .guard cmp (← atLine (operand scope .word a)) (← atLine (operand scope .word b))
          (← body decls out ret scope rest)
    let op :: dst :: raw := ln.words | throw s!"{ln.location}: expected scalar instruction"
    let some t := decls.lookup dst | throw s!"{ln.location}: unknown destination '{dst}'"
    if (scope.lookup dst).isSome then throw s!"{ln.location}: '{dst}' is already live"
    if dst == out && rest.map (·.words) != [["return", "ok"]] then
      throw s!"{ln.location}: publish the output immediately before return"
    let guarded := raw.getLast? == some "?"
    let required := op == "fp.from_bits" && t == .fp .binary32
    if guarded != required then throw s!"{ln.location}: invalid refusal edge for {op}"
    let xs := if guarded then raw.dropLast else raw
    let ⟨ts,instr⟩ ← atLine (operation scope t op xs)
    return .bind instr (← atLine (arguments scope ts xs)) (← body decls out ret ((dst,t)::scope) rest)

private def entries (slots : List Slot) : Result Scope :=
  slots.mapM fun s => do
    if s.loanFrom.isSome then throw "borrowed slots do not belong to this scalar region"
    return (s.name, ← kind s.ty)

private def check (p : Proc) : Result Procedure := do
  unless !p.isPrivate && p.params.isEmpty && p.labels.isEmpty && p.foreignSymbol.isNone &&
      p.byteMap.isNone && p.tabulate.isNone do throw "expected a straight-line scalar procedure"
  let live := p.args.filter (·.live)
  let [out] := p.args.filter (!·.live) | throw "expected one initially vacant output"
  let inputs ← entries live
  let names := live.map (·.name)
  unless p.no.Perm names && p.yes.Perm (out.name :: names) do
    throw "scalar exits must preserve inputs and publish output only on success"
  let t ← kind out.ty
  return ⟨p.name, types inputs, t, ← body (← entries p.slots) out.name t inputs p.body.toList⟩

/-- The host supplies source texts as a linked unit. Until shared type
    registration, only these two predeclared names enter the nominal catalog. -/
def elaborate (sources : List (String × String)) : Result (List Procedure) := do
  let prelude := ("<scalar types>", "record f32\nrecord f64")
  let parsed ← Vive.Values.parseProgram (prelude :: sources)
  unless parsed.records.length == 2 do throw "this proposal accepts scalar procedures only"
  parsed.procs.mapM fun p => (check p).mapError (fun e => s!"{p.location}: {e}")

end Vive.IEEE.Scalar
