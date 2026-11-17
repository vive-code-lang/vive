import Vive.Source.Signature
import Vive.Core.LayoutFamilies
import Vive.Core.LiteralTable
import Vive.Surface.Syntax

/-! Raw procedure declarations collected before linked names and layouts are resolved. -/
namespace Vive.Core.Syntax

open Vive.SourceSlots (identifier)

def expectedDeclaration : String :=
  "expected an import, type, record, resource, procedure, method, binding, table or map declaration"

structure RawProc where
  header : Line
  name : String
  sig : List String
  frame : Option Vive.Source.Signature := none
  cold : Bool := false
  isPrivate : Bool
  body : Array Line := #[]
  byteMap : Option MapSpec := none
  mapArgs : Option (List String) := none
  tableWidth : Option WordWidth := none
  nativeLeaf : Option NativeLeaf := none
  foreignMode : ForeignMode := .localCall
  isMethod : Bool := false
  deriving Inhabited

def RawProc.expandMap (sets : List LayoutSet) (ln : Line) (isPrivate : Bool) (args : List String) : Result (List RawProc) := do
  let message := "expected 'map name [reverse] input-layout output-layout procedure' or 'map name inplace layout procedure'"
  let name :: layouts := args | throw message
  let reverseInput := layouts.head? == some "reverse"
  let src :: dst :: mapper :: opts := (if reverseInput then layouts.drop 1 else layouts) | throw message
  let capture ← match opts with
    | [] => pure none
    | ["with", "word"] => pure (some MapCapture.word)
    | ["with", "bytes"] => pure (some MapCapture.bytes)
    | _ => throw "expected map option 'with word' or 'with bytes'"
  let mapper ← identifier mapper
  return (← layoutInstances sets name src dst).map fun (name, input, separateOutput) =>
    let spec := { input, separateOutput, mapper, capture, reverseInput : MapSpec }
    { header := ln, name, sig := [], isPrivate, byteMap := some spec }

def RawProc.pendingMap (ln : Line) (isPrivate : Bool) (args : List String) : RawProc :=
  { header := ln, name := "", sig := [], isPrivate, mapArgs := some args }

def RawProc.table (ln : Line) (isPrivate : Bool) (args : List String) : Result RawProc := do
  let [name, width] := args | throw "expected 'table name u8|u16|u32|u64'"
  return { header := ln, name := ← identifier name, sig := [], isPrivate, tableWidth := some (← Core.tableWidth width) }

def RawProc.foreign (header : Line) (args : List String) : Result RawProc :=
  match args with
  | "trusted" :: contract :: "nounwind" :: "proc" :: name :: "c" :: symbol :: sig => do
    let mode ← match contract with
      | "threadsafe" => pure ForeignMode.threadSafe
      | "transfer" => pure ForeignMode.transport
      | _ => throw "expected threadsafe or transfer foreign contract"
    return make name symbol sig mode
  | "trusted" :: "nounwind" :: "noescape" :: "proc" :: name :: "c" :: symbol :: sig =>
    pure (make name symbol sig .noescape)
  | "trusted" :: "nounwind" :: "proc" :: name :: "c" :: symbol :: sig =>
    pure (make name symbol sig .localCall)
  | _ => throw expectedDeclaration
where
  make (name symbol : String) (sig : List String) (mode : ForeignMode) : RawProc :=
    { header, name, sig, isPrivate := true, nativeLeaf := some (.external symbol), foreignMode := mode }

private def ambientExpr (p : IEEE.Precision) : Vive.Surface.Expr → Result IEEE.Expression
  | .name t => do
    let some n := (t.text.drop 1).toNat? | throw "expected a positional floating input such as x0"
    unless t.text == "x" ++ toString n do throw "expected a positional floating input such as x0"
    return .input n
  | .call t args => do
    if let some fn := IEEE.mathIndex? IEEE.unaryMath t.text then
      let #[x] := args | throw s!"expected {t.text}(value)"
      return .math1 fn (← ambientExpr p x)
    if let some fn := IEEE.mathIndex? IEEE.binaryMath t.text then
      let #[l,r] := args | throw s!"expected {t.text}(left, right)"
      return .math2 fn (← ambientExpr p l) (← ambientExpr p r)
    if t.text == "select" then
      let #[.binary cmp l r, yes, no] := args | throw "expected select(comparison, yes, no)"
      let some cmp := IEEE.Comparison.ofSymbol? cmp.text | throw "expected a floating comparison"
      return .select cmp (← ambientExpr p l) (← ambientExpr p r) (← ambientExpr p yes) (← ambientExpr p no)
    let #[.literal _ n] := args | throw "expected bits(integer) for a floating constant"
    unless t.text == "bits" do throw "expected bits(integer) for a floating constant"
    let width := if p == .binary32 then 32 else 64
    unless n < 2^width do throw s!"floating constant exceeds {p.spelling} representation"
    return .bits n.toUInt64
  | .unary t arg => do
    unless t.text == "-" do throw "expected unary minus"
    return .neg (← ambientExpr p arg)
  | .binary t l r => do
    let op : IEEE.Binary ← match t.text with
      | "+" => pure .add | "-" => pure .sub | "*" => pure .mul | "/" => pure .div
      | _ => throw "expected floating addition, subtraction, multiplication or division"
    return .binary op (← ambientExpr p l) (← ambientExpr p r)
  | _ => throw "expected an arithmetic expression over positional floating inputs"

private def ambientFormula (p : IEEE.Precision) (source : List String) : Result IEEE.Expression := do
  let parse := do
    let e ← Vive.Surface.expression
    Vive.Surface.expect "<eof>"
    return e
  let tokens ← Vive.Surface.lexFrame "<ambient>" (String.intercalate " " source) 1
  let formula ← ambientExpr p (← Vive.Surface.Pass.finish parse {path := "<ambient>",tokens}).1
  let inputs := formula.inputs
  let mut used := Array.replicate inputs.length false
  for i in inputs do
    if i >= used.size then throw "ambient expression inputs must be numbered consecutively from x0"
    used := used.set! i true
  if (used.toList.dropWhile id).contains true then throw "ambient expression inputs must be numbered consecutively from x0"
  return formula

def RawProc.ambient (header : Line) (name spelling : String) (expr : List String) : Result RawProc := do
  let op : AmbientOp ← match spelling with
    | "f32.expr" => do pure (.expression .binary32 (← ambientFormula .binary32 expr))
    | "f64.expr" => do pure (.expression .binary64 (← ambientFormula .binary64 expr))
    | "f32.call_expr" | "f32.native_expr" | "f32.region_expr" => do
      pure (.expressionCall .binary32 (← ambientFormula .binary32 expr) (policy spelling))
    | "f64.call_expr" | "f64.native_expr" | "f64.region_expr" => do
      pure (.expressionCall .binary64 (← ambientFormula .binary64 expr) (policy spelling))
    | _ => do
      let some op := AmbientOp.operation? spelling | throw s!"unknown ambient instruction '{spelling}'"
      unless expr.isEmpty do throw s!"unexpected operands after '{spelling}'"
      pure op
  let sig := ["in"] ++ op.signature ++ ["ok", "=", "result", "err", "="]
  return { header, name := ← identifier name, sig, isPrivate := true, nativeLeaf := some (.ambient op) }
where
  policy (s : String) : ExpressionPolicy :=
    if s.endsWith ".call_expr" then .strictCall else if s.endsWith ".region_expr" then .region else .nativeCall

/-- Instructions following a pipe keep assembler punctuation and comments. -/
def RawProc.assembly (header : Line) (args : List String) (body : Array Line) : Result RawProc := do
  let "proc" :: name :: sig := args | throw "expected private asm proc NAME in ..."
  let mut variants : List Assembly.Variant := []
  for line in body do
    match line.words, variants with
    | "target" :: arch :: features, previous =>
      let arch ← match arch with
        | "aarch64" => pure Assembly.Arch.aarch64
        | "x86_64" => pure Assembly.Arch.x86_64
        | name => if name.startsWith "__" && Vive.Identifier.valid name then pure (.targetMacro name)
                  else throw s!"{line.location}: expected an architecture or target macro"
      let features ← features.mapM fun f => do
        let some feature := Assembly.Feature.parse arch f | throw s!"{line.location}: invalid ISA feature '{f}'"
        return feature
      variants := {arch, features} :: previous
    | "clobber" :: regs, v :: tail =>
      unless regs.all (fun r => Vive.Identifier.valid r) do throw s!"{line.location}: invalid register clobber"
      variants := {v with clobbers := v.clobbers ++ regs} :: tail
    | ["|", instruction], v :: tail =>
      variants := {v with instructions := v.instructions.push instruction} :: tail
    | _, _ => throw s!"{line.location}: expected target, register clobber or | instruction"
  if variants.isEmpty || variants.any (·.instructions.isEmpty) then throw "empty assembly implementation"
  return {header, name := ← identifier name, sig, isPrivate := true, foreignMode := .noescape,
          nativeLeaf := some (.assembly variants.reverse)}

end Vive.Core.Syntax
