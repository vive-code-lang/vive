-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs
import Vive.Compiler.Correspondence.Expression.Actions

/-! A word operator in an authored expression denotes the established
    arithmetic action sequence. We name its intermediate values in
    evaluation order. The caller's destination is published only after
    each action that can refuse has succeeded. -/
namespace Vive.Compiler.Correspondence.Framed

def result (target : Option String) (ty := "word") : Read String :=
  match target with
  | some dst => pure dst
  | none => temporary ty

private def symbol (name : String) (index : Nat) : Symbol :=
  match name.toNat? with
  | some n => .word n.toUInt64
  | none => .value 0 index

private def applySymbol (env : Array (Array String)) : Symbol → Read String
  | .word w => pure (toString w)
  | .value i j =>
    match (env[i]?).bind (·[j]?) with
    | some v => pure v
    | none => throw "missing word operand"
  | .vacant => throw "expected a word operand"

private def binaryName : Core.IR.Bin → Read String
  | .add => pure "add" | .sub => pure "sub" | .mul => pure "mul"
  | .mulHi => pure "mulhi" | .band => pure "and" | .bor => pure "or"
  | .xor => pure "xor" | .shl => pure "shl" | .shr => pure "shr"
  | _ => throw "expected binary word arithmetic"

def testName : Core.IR.Cmp → String
  | .eq => "eq" | .lt => "lt" | .le => "le"

/-- Name the physical result of each arithmetic action. While a check
    remains, use private storage before publishing an authored destination. -/
private def realize (site : Surface.Site) (meaning : Meaning) (a b : String)
    (target : Option String) : Read String := do
  if let .word value := meaning.result then
    let some dst := target | return toString value
    effect site "set" [dst, toString value]
    return dst
  let .value row slot := meaning.result | throw "expected an arithmetic result"
  let held := row < meaning.actions.length
  let final ← result (if held then none else target)
  let slotAt := fun i j => result (if (i, j) = (row, slot) then some final else none)
  let mut env := #[#[a, b]]
  for action in meaning.actions do
    let value := applySymbol env
    match action with
    | .binary op l r =>
      let dst ← slotAt env.size 0
      effect site (← binaryName op) [dst, ← value l, ← value r]
      env := env.push #[dst]
    | .test cmp l r =>
      effect site (testName cmp) [← value l, ← value r] .propagate
      env := env.push #[]
    | .divide l r =>
      let other := (← read).privateStem.val
      modify fun st => {st with program := {st.program with discardedWord? := some other}}
      let (q,rem) := if slot == 0 then (final,other) else (other,final)
      effect site "divmod" [q, rem, ← value l, ← value r] .propagate
      env := env.push #[q, rem]
    | _ => throw "expected word arithmetic actions"
  if held then
    if let some dst := target then
      effect site "set" [dst, final]
      return dst
  return final

def arithmetic (op : Surface.Token) (a b : String) (target : Option String) : Read String := do
  let wrap := (← read).source.body.logical.arithmetic.word == .wrapping
  let meaning ← liftM (Expression.operationMeaning op.text wrap (symbol a 0) (symbol b 1))
  let start := (← get).program.commands.size
  let dst ← realize op.toSite meaning a b target
  let s ← get
  let refusal := s.refusal?
  let use := Surface.Frame.Calculation.mk op.text wrap a b dst start s.program.commands.size refusal
  set {s with program := {s.program with calculations := s.program.calculations.push use}}
  return dst

end Vive.Compiler.Correspondence.Framed
