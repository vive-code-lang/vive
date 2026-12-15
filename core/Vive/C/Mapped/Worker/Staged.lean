-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Scalar.Header.Tokens
import Vive.C.Mapped.Worker.Providers.Public

/-! Read and run one public result stage, including the ready byte
of a snapshot. A refusing adapter does not read its local result. -/
namespace Vive.C.Mapped.Body.Public
open Read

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
  status : Scalar.StatusTest
  deriving Repr,DecidableEq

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

structure Formal where
  name : String
  type_ : String
  value : Option String
  output : Bool
  deriving Repr,DecidableEq

private def parameter (ds : Aliases) : Read Formal := do
  let ro ← accept "const"
  let type_ ← named
  let p ← accept "*"
  let name ← named
  guard (Scalar.Lexer.identifier name)
  let value := ds.lookup type_
  guard (if value.isSome then p else !ro && (Scalar.CType.parse? type_).isSome)
  return ⟨name,type_,value,p && !ro⟩

def header (text : String) : Option (String × List Formal × Formal × Scalar.Tokens) := do
  let (ds,text) ← if "#ifndef".isPrefixOf text then declarations (text.splitOn "\n") else some ([],text)
  guard ((ds.map Prod.fst).Nodup)
  let (none,name,params,ts) ← Scalar.Parser.Tuple.functionWith (parameter ds) text | none
  let out :: tail := params.reverse | none
  guard (out.output && tail.all (!·.output))
  return (name,tail.reverse,out,ts)

private def localName (a : Formal) : Read String := do
  let some ty := a.value | return a.name
  equal named ty
  let tmp ← named
  guard (Scalar.Lexer.identifier tmp)
  equal (after "=" named) a.name
  skip "->value;"
  return tmp

private def outgoing (dst : Formal) : Read (Stage × String) := do
  let ty ← named
  let slot ← named
  skip ";"
  guard (Scalar.Lexer.identifier slot)
  if let some alias := dst.value then
    guard (ty == dst.type_)
    equal named slot
    skip ".ready = 1;"
    return (.snapshot alias,slot)
  let stage ← liftM ((Scalar.CType.parse? ty).bind Stage.scalar)
  guard (dst.type_ == if stage == .flag then "uint64_t" else ty)
  return (stage,slot)

/-- Resolve the local copies, one staged result, the status test
and the final store as one complete public call. -/
def publish (name : String) (names local_ : List String) (out : Formal) : Read (String × List Bool × Stage × Scalar.StatusTest) := do
  let (stage,slot) ← outgoing out
  skip "if ("
  let negated ← accept "!"
  let target ← named
  guard (Scalar.Lexer.identifier target && (name :: target :: out.name :: slot :: names ++ local_).Nodup)
  skip "("
  let pointers ← local_.mapM fun arg => do
    let p ← accept "&"
    equal named arg
    skip ","
    return p
  equal (after "&" named) slot
  if out.value.isSome then skip ".value"
  skip ")"
  unless negated do skip "!= 1"
  equal (after ") return false; *" named) out.name
  equal (after "=" named) slot
  skip "; return true; }"
  return (target,pointers,stage,if negated then .nonzero else .one)

def commit (name : String) (xs : List Formal) (out : Formal) : Read (String × List Bool × Stage × Scalar.StatusTest) := do
  let local_ ← xs.mapM localName
  let names := (xs.filter (·.value.isSome)).map Formal.name
  publish name names local_ out

def parse (text : String) : Option Adapter := do
  if !("#ifndef".isPrefixOf text) then
    let (name,params,ts) ← Scalar.Parser.adapterStart text
    if let some a := Scalar.Parser.adapterBody name params ts then
      return ⟨name,a.target,a.inputs,a.checks,← Stage.scalar a.result,.nonzero⟩
  let (name,xs,out,ts) ← header text
  guard (xs.all (·.value.isNone))
  let (checks,ts) := Scalar.Parser.checks {names := xs.map Formal.name} ts
  let (target,pointers,stage,status) ← complete (commit name xs out) ts
  let inputs ← (xs.zip pointers).mapM fun (x,p) => do
    return Scalar.Variable.mk (← Scalar.CType.parse? x.type_) x.name p
  return ⟨name,target,inputs,checks,stage,status⟩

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

/-- A signed status of -1 refuses the public call without reading
the result local. This worker group makes no provider calls. -/
def Stage.checked (stage : Stage) (index : Nat) (old : Option Cell) : Body.State → Status
  | .trapped => .returned false old
  | state => stage.finish index old state

def Stage.invoke (stage : Stage) (n : Nat) (u : TranslationUnit) (svc : Scalar.Foreign.Service σ)
    (name : String) (cells : Cells) (old : Option Cell) (st : σ) (k : Nat) (test : Scalar.StatusTest := .nonzero) :=
  match test with
  | .nonzero =>
    let (status,final) := Body.Providers.invoke u Mapped.Words.vacant svc name cells st k
    (stage.finish n old status,final)
  | .one =>
    let status := Body.invoke Mapped.Words.vacant u.definitions name cells k (types := products u.declarations)
    (stage.checked n old status,st)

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
  return a.stage.invoke a.inputs.length u.unit svc a.target (supplied xs) old st fuel a.status

end Vive.C.Mapped.Body.Public
