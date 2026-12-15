-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Scalar.Header.Tokens
import Vive.C.Mapped.Worker.Providers.Public

/-! Read and run one public result stage, including the ready byte
of a snapshot. A refusing adapter does not read its local result. -/
namespace Vive.C.Mapped.Body.Public
open Scalar.Header (consume)

inductive Stage where
  | word | flag | fixed (rep : Core.IntRep)
  | snapshot (alias : String)
  deriving Repr,DecidableEq

def Stage.scalar : Scalar.CType → Option Stage
  | .boolean => some .flag
  | .fixed r => some (if r == Core.IntDomain.word.rep then .word else .fixed r)
  | _ => none

structure Adapter where
  name : String
  target : String
  inputs : List Scalar.Variable
  checks : List Scalar.Expr
  stage : Stage
  deriving Repr,DecidableEq

private def parameter (ty : String) : Scalar.TokenReader (Sum Scalar.Variable String)
  | .name s :: .symbol "*" :: .name out :: ts =>
    if s == ty && Scalar.Lexer.identifier out then some (.inr out,ts) else none
  | ts => do
    let (v,ts) ← Scalar.Parser.variable? .ordinary ts
    return (.inl v,ts)

abbrev Aliases := List (String × String)

def declarations : List String → Option (Aliases × String)
  | start :: define_ :: decl :: "#endif" :: rows => do
    let .name alias :: ts ← Scalar.Header.consume "typedef struct {" (← Scalar.Lexer.tokenize decl) | none
    let [.name ty,.symbol ";"] ← Scalar.Header.consume "value; uint8_t ready; }" ts | none
    guard (Scalar.Lexer.identifier alias && Scalar.Lexer.identifier ty)
    guard (start == "#ifndef VV_DECL_" ++ ty && define_ == "#define VV_DECL_" ++ ty)
    let (ds,text) ← declarations rows
    return ((ty,alias)::ds,text)
  | rows => some ([],String.intercalate "\n" rows)

def snapshot (text : String) : Option Adapter := do
  let ([(ty,alias)],body) ← declarations (text.splitOn "\n") | none
  let (none,name,params,ts) ← Scalar.Parser.Tuple.functionWith (parameter ty) body | none
  let .inr out :: rev := params.reverse | none
  let inputs ← rev.reverse.mapM (fun v => match v with | .inl x => some x | _ => none)
  let names := inputs.map Scalar.Variable.name
  let (checks,ts) := Scalar.Parser.checks {names} ts
  let .name carrier :: .name slot :: ts := ts | none
  guard (carrier == ty && Scalar.Lexer.identifier slot)
  let .name target :: .symbol "(" :: ts ← consume ("; " ++ slot ++ ".ready = 1; if (!") ts | none
  guard (Scalar.Lexer.identifier target && (name :: target :: out :: slot :: names).Nodup)
  let (passed,ts) ← Scalar.Parser.arguments inputs ts
  let [] ← consume ("&" ++ slot ++ ".value)) return false; *" ++ out ++ " = " ++ slot ++ "; return true; }") ts | none
  return ⟨name,target,passed,checks,.snapshot alias⟩

def parse (text : String) : Option Adapter := do
  if let some (name,params,ts) := Scalar.Parser.adapterStart text then
    let a ← Scalar.Parser.adapterBody name params ts
    return ⟨name,a.target,a.inputs,a.checks,← Stage.scalar a.result⟩
  snapshot text

def Stage.accepts : Stage → CType → Bool
  | .word,.word | .flag,.flag => true
  | .fixed r,.fixed k => r == k
  | .snapshot name,.product alias _ => name == alias
  | _,_ => false

def Adapter.calls (a : Adapter) (w : Function) : Bool :=
  let n := a.inputs.length
  a.target == w.name && w.params.map Variable.pointer == a.inputs.map Scalar.Variable.pointer ++ [true] &&
  some ((w.params.take n).map Variable.ty) == a.inputs.mapM (CType.scalar ∘ Scalar.Variable.ty) && w.params[n]?.any (fun v => a.stage.accepts v.ty)

/-- On success the adapter commits one caller object. A snapshot
contains both the payload and its initialized ready byte. -/
structure Cell where
  value : Datum
  ready : Option UInt8
  deriving Repr,DecidableEq

def Stage.cell : Stage → Datum → Cell
  | .snapshot _,v => ⟨v,some 1⟩
  | .flag,.flag b => ⟨.word (if b then 1 else 0),none⟩
  | _,v => ⟨v,none⟩

inductive Status where
  | running
  | undefined
  | returned (ok : Bool) (result : Option Cell)
  deriving Repr,DecidableEq

def Stage.finish (stage : Stage) (index : Nat) (old : Option Cell) : Body.State → Status
  | .running .. => .running
  | .undefined | .trapped => .undefined
  | .returned false _ => .returned false old
  | .returned true cells => match cells index with
    | none => .undefined
    | some v => .returned true (some (stage.cell v))

def Stage.invoke (stage : Stage) (n : Nat) (u : TranslationUnit) (svc : Scalar.Foreign.Service σ)
    (name : String) (cells : Cells) (old : Option Cell) (st : σ) (k : Nat) :=
  let (status,final) := Body.Providers.invoke u Mapped.Words.vacant svc name cells st k
  (stage.finish n old status,final)

inductive Input where
  | word (n : UInt64)
  | flag (b : Bool)
  | fixed (rep : Core.IntRep) (bits : UInt64)

def Input.ty : Input → Scalar.CType
  | .word _ => .u64
  | .flag _ => .boolean
  | .fixed r _ => .fixed r

def Input.value : Input → Int
  | .word n => n.toNat
  | .flag b => if b then 1 else 0
  | .fixed r bits => r.decode bits

def Input.cell : Input → Datum
  | .word n => .word n
  | .flag b => .flag b
  | .fixed r bits => .word (Core.intWord (r.decode bits))

def values (xs : List Input) := xs.map Input.value
def supplied (xs : List Input) : Cells := fun i => xs[i]?.map Input.cell

def invoke (u : Export) (svc : Scalar.Foreign.Service σ) (xs : List Input) (old : Option Cell) (st : σ) (fuel : Nat) :
    Status × σ := Id.run do
  let some a := u.unit.definitions.getLast?.bind parse | return (.undefined,st)
  let some admit := Scalar.admitted (Scalar.lookupInputs a.inputs (values xs)) a.checks | return (.undefined,st)
  if !admit then return (.returned false old,st)
  return a.stage.invoke a.inputs.length u.unit svc a.target (supplied xs) old st fuel

end Vive.C.Mapped.Body.Public
