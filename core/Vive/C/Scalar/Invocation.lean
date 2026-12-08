-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Function

/-!
# Calls between scalar workers

A direct call passes scalar values and addresses of scalar objects.
The callee has an independent local frame. A pointer parameter names
one object of the suspended caller. The profile permits no other
observer of those objects during the call, requires separate pointer
arguments, and excludes pointer escape. We represent each borrowed
cell in the callee frame for the duration of the call and restore it
to its address on either return.
-/
namespace Vive.C.Scalar

structure Actual where
  place : Place
  pointer : Bool
  deriving DecidableEq, Repr

structure Invocation (A : Type := Actual) where
  symbol : String
  args : List A
  yes : String
  no : String
  deriving DecidableEq, Repr

def Invocation.exit (site : Invocation A) (ok : Bool) := if ok then site.yes else site.no

namespace Parser

def actual (ts : Tokens) : Option (Actual × Tokens) := do
  let (pointer,rest) := match ts with
    | .symbol "&" :: rest => (true,rest)
    | ts => (false,ts)
  let (.outer p,tail) ← object {} rest | none
  return (⟨p,pointer⟩,tail)

/-- Address of a scalar compound literal initialized by a variable
    load. The separate temporary has the indicated integer carrier. -/
def wordTemporary (ts : Tokens) : Option (CType × Place × Tokens) := do
  let .name "vv_arg_address" :: .symbol "(" :: .name "VV_LITERAL" :: .symbol "(" :: .name ty :: .symbol ")" :: .symbol "{" :: ts := ts | none
  let carrier ← match ty with
    | "uint32_t" => some CType.u32
    | "uint64_t" => some CType.u64
    | _ => none
  let (.load (.outer p), .symbol "}" :: .symbol ")" :: tail) ← head (2*ts.length+1) {} ts | none
  return (carrier,p,tail)

def callHeadWith {α : Type} (read : Tokens → Option (α × Tokens)) : Tokens → Option (String × List α × Tokens)
  | .name symbol :: .symbol "(" :: ts => do
    guard (Lexer.identifier symbol)
    if let .symbol ")" :: rest := ts then return (symbol,[],rest)
    let (args,rest) ← parametersWith read ts.length ts
    return (symbol,args,rest)
  | _ => none

def invocationWith {α : Type} (read : Tokens → Option (α × Tokens)) : Tokens → Option (Invocation α × Tokens)
  | .name "if" :: .symbol "(" :: ts => do
    let (sym,args,.symbol ")" :: rest) ← callHeadWith read ts | none
    let (yes,rest) ← jump rest
    let (no,rest) ← jump rest
    return (⟨sym,args,yes,no⟩,rest)
  | ts => do
    let (sym,args,.symbol ";" :: rest) ← callHeadWith read ts | none
    let (label,rest) ← jump rest
    return (⟨sym,args,label,label⟩,rest)

/-- Read all three destinations of a signed worker reply. Both tests
    must use the result of the same call. Zero takes the last jump. -/
def signedJumps (status : String) (ts : Tokens) : Option (String × String × String × Tokens) := do
  let (yes,ts) ← test ">" ts
  let (fault,ts) ← test "<" ts
  let (no,ts) ← jump ts
  return (yes,no,fault,ts)
where
  test (op : String) : Tokens → Option (String × Tokens)
    | .name "if" :: .symbol "(" :: .name id :: .symbol cmp :: .number 0 :: .symbol ")" :: ts =>
      if id == status && cmp == op then jump ts else none
    | _ => none

def callHead := callHeadWith actual
def invocation := invocationWith actual

end Parser

/-- C evaluates a value argument and applies the parameter conversion.
    A pointer argument transfers an object with its existing contents.
    Passing its address does not read an uninitialized value. -/
def Actual.pass (arg : Actual) (formal : Variable) (addr : Address) (store : Store) : Option Cell := do
  guard (arg.pointer == formal.pointer)
  let cell ← store (addr arg.place)
  if arg.pointer then
    guard (cell.ty == formal.ty && cell.writable)
    return cell
  return ⟨formal.ty, some (formal.ty.convert (← cell.contents)),true⟩

def Invocation.transferred (call : Invocation) (formals : List Variable) (addr : Address) (store : Store) : Store :=
  fun i => do (← call.args[i]?).pass (← formals[i]?) addr store

def Invocation.separate (call : Invocation) (addr : Address) :=
  ((call.args.filter (·.pointer)).map (addr ·.place)).Nodup

instance (call : Invocation) (addr : Address) : Decidable (call.separate addr) :=
  inferInstanceAs (Decidable (List.Nodup _))

abbrev ArgumentReader := Invocation → List Variable → Address → Store → Store

/-- Parameter bindings must be defined, with distinct restricted objects. -/
abbrev Invocation.accepts (call : Invocation) (formals : List Variable) (addr : Address) (store : Store)
    (supply : ArgumentReader := Invocation.transferred) :=
  call.separate addr ∧ call.args.length = formals.length ∧
    ∀ i ∈ List.range formals.length, (supply call formals addr store i).isSome

def Invocation.enter (call : Invocation) (formals : List Variable) (fresh : Store)
    (addr : Address) (store : Store) (supply : ArgumentReader := Invocation.transferred) : Option Store :=
  if call.accepts formals addr store supply then
    some (fun i => if i < formals.length then supply call formals addr store i else fresh i)
  else none

def Invocation.referent (call : Invocation) (addr : Address) (cell : Nat) : Option Nat :=
  call.args.findIdx? fun arg => arg.pointer && addr arg.place == cell

def Invocation.restore (call : Invocation) (addr : Address) (caller child : Store) : Store :=
  fun i => match call.referent addr i with
    | some j => child j
    | none => caller i

end Vive.C.Scalar
