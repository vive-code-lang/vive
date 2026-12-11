-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Policy
import Vive.Compiler.Correspondence.Marked.Validation
import Vive.Compiler.Correspondence.Expression.Source
import Vive.Compiler.Correspondence.Selection.Instances

/-!
# Reading a prefix of marked Surface acquisitions

This reader starts with the resolved brace body. Its protocol follows
the written order of marked bindings, their policy tokens, the named
resource's finalizer and the checked provider interface. For a partial
acquisition it specifies the entire continuation through public return.
The source after the last successful acquisition belongs to a separate
obligation. No emitted instructions participate in reading the contract.
-/

namespace Vive.Compiler.Correspondence.Marked
open Core
open Vive.Surface.Ownership (FailurePolicy)

/-- Provider interfaces name their original declarations. Use the same
selection table as the worker graph for the concrete call symbols. -/
def selectProviders (named : Selection.Names) (c : Expression.Source) : Expression.Source :=
  {c with resolve := fun n =>
    match c.resolve n with
    | some original => some ((Selection.symbolOf named ⟨original, []⟩).getD original)
    | none => (named.find? fun (instance_, _) => instance_.spelling == n).map Prod.snd}

def domain (types : Surface.TypeEnv) (ty : Surface.Ty) : Result Domain := do
  if ty == .named "Bool" then return .natural 0 1
  let some d := types.domain ty | throw s!"expected a scalar, found '{ty.spelling}'"
  if d.lower < 0 then
    unless SignedWord.fits d.lower && SignedWord.fits d.upper do throw s!"'{ty.spelling}' exceeds a signed word"
    return .integer d.lower d.upper
  unless d.upper < 2^64 do throw s!"'{ty.spelling}' exceeds an unsigned word"
  return .natural d.lower.toNat.toUInt64 d.upper.toNat.toUInt64

def scalar (types : Surface.TypeEnv) (e : Surface.Provider.EdgePlan) (ty : Surface.Ty) : Result Scalar := do
  let payload ← if let some x := e.singleton then pure (Payload.singleton x.toUInt64)
    else match e.outputs.toList with
      | [slot] => pure (.slot slot)
      | _ => throw "requires one returned word per scalar payload"
  return ⟨payload, ← domain types ty⟩

def provider (c : Expression.Source) (name : String) :
    Result (String × Surface.Provider.CallPlan × Surface.FunctionType) := do
  let some p := c.providers[name]? | throw s!"'{name}' needs a checked provider"
  let some sig := c.types.signatures[name]? | throw s!"missing signature of '{name}'"
  let some target := c.resolve p.callee | throw s!"missing target for '{name}'"
  return (target, p, sig)

def finalizer (c : Expression.Source) (owner : String) : Result Finalizer := do
  let some (some f) := c.types.resources[owner]? | throw s!"'{owner}' has no designated operation"
  let (name, p, sig) ← provider c f
  let [slot] := p.inputs.toList | throw s!"'{f}' must receive one owner"
  let .result success refusal := sig.result | throw s!"'{f}' must return a Result"
  return ⟨name, slot, ← scalar c.types p.ok success, ← scalar c.types p.err refusal⟩

def policy (p : Surface.Token) : Result FailurePolicy :=
  match p.text with
  | "keep" => .ok .keep
  | "replace" => .ok .replace
  | name => .error s!"unknown failure policy '{name}'"

def procedure (c : Expression.Source) (n : Surface.Token) : Result String := do
  let some (.procedure name) := (c.fn.exprs[n.toSite.key]?).bind (·.call)
    | throw s!"'{n.text}' must resolve to a procedure"
  return name

def input (c : Expression.Source) : Surface.Expr → Result Atom
  | .literal _ n => pure (.literal n.toUInt64)
  | .unary op (.literal _ n) => if op.text == "-" then pure (.literal (0 - n.toUInt64)) else throw "unsupported unary literal"
  | .boolean _ b => pure (.literal (if b then 1 else 0))
  | .name token => do
    let some i := c.fn.params.findIdx? (·.1 == token.text) | throw s!"'{token.text}' must name an input"
    return .input i
  | _ => throw "requires a literal or a named parameter"

def binding (c : Expression.Source) (p : Surface.Token) (expr : Surface.Expr) : Result Acquire := do
  let .call n args := expr | throw "requires a direct acquisition call"
  let (target, plan, sig) ← provider c (← procedure c n)
  let .result (.named owner) error := sig.result | throw "requires an owner Result"
  let [slot] := plan.ok.outputs.toList | throw "requires a single owner on success"
  unless plan.inputs.size == args.size do throw "requires one provider slot per argument"
  let values ← args.toList.mapM (input c)
  let inputs := (plan.inputs.toList.zip values).map fun (i, v) => Binding.mk i v
  return ⟨target, inputs, slot, ← scalar c.types plan.err error, ← finalizer c owner, ← policy p⟩

def leading (c : Expression.Source) : List Surface.Stmt → Result (List Acquire)
  | .usingOwner p _ e :: rest => do return (← binding c p e) :: (← leading c rest)
  | _ => pure []

def guards (bounds : List Domain) (next : Protocol) : Protocol :=
  bounds.zipIdx.foldr (fun (d, i) body => d.guard (.input i) body (.returns false [])) next

structure Prefix where
  inputs : List Domain
  scopes : List Acquire
  deriving Repr

def Prefix.ports (p : Prefix) : Ports := Ports.scalar p.inputs.length

def Prefix.protocol (p : Prefix) : Protocol :=
  guards p.inputs (acquire p.ports 0 [] p.scopes fun _ _ => .free)

def readPrefix (c : Expression.Source) : Result Prefix := do
  let .function fn := c.fn.decl.value | throw "requires a function declaration"
  let .statements body := fn.body | throw "requires a brace body"
  let scopes ← leading c body.toList
  if scopes.isEmpty then throw "no leading marked acquisition"
  let .result good bad := c.fn.result | throw "requires a Result return"
  discard <| domain c.types good
  discard <| domain c.types bad
  let inputs ← c.fn.params.toList.mapM fun (_, ty) => domain c.types ty
  return ⟨inputs, scopes⟩

structure Certificate (c : Expression.Source) (q : CheckedProc) where
  plan : Prefix
  authored : readPrefix c = .ok plan
  checked : Validation q plan.protocol

/-- Validate the partial-acquisition protocol against the selected worker. -/
def certify (c : Expression.Source) (q : CheckedProc) : Result (Certificate c q) := do
  match h : readPrefix c with
  | .error reason => throw reason
  | .ok plan =>
    let checked ← validate q plan.protocol
    return ⟨plan, h, checked.down⟩

end Vive.Compiler.Correspondence.Marked
