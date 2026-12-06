-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Destructors
import Vive.C.Objects.Machine.Scoped
import Vive.C.Objects.Machine.Packed

namespace Vive.C.Objects.Machine
open Scalar (Expr Place Tokens)

/-- One complete labeled block of a worker with typed views. -/
inductive Block where
  | ret (flag : Bool)
  | jump (target : String)
  | assign (dst : Place) (rhs : Expr) (target : String)
  | branch (test : Expr) (yes no : String)
  | byte (test : Option Expr) (access : Views.Transfer)
  | packed (access : Views.Packed)
  | fragment (f : Scalar.Fragment)
  | object (cmd : Command)
  | equal (dst left right : Place) (target : String)
  deriving DecidableEq, Repr

private def parsePlain : Tokens → Option Block
  | [.name "return",.name "true",.symbol ";",.name "return",.name "false",.symbol ";"]
  | [.name "return",.name "true",.symbol ";"] => some (.ret true)
  | [.name "return",.name "false",.symbol ";"] => some (.ret false)
  | tokens => do
    if let some (t,[]) := Views.Transfer.parse tokens then
      let (guard_,_) ← Views.Transfer.preamble tokens
      return .byte (guard_.map Prod.fst) t
    if let some (t,[]) := Views.Packed.parse tokens then return .packed t
    let (f,[]) ← Scalar.Parser.fragment tokens | none
    match f with
    | ⟨[],[],label⟩ => return .jump label
    | ⟨[],[.assign (.outer p) x],label⟩ => return .assign p x label
    | ⟨[],[.branch t y],n⟩ => return .branch t y n
    | _ => return .fragment f

private def member (field : String) (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer (.field p key)),rest) ← Scalar.Parser.head (2 * ts.length + 1) {} ts | none
  guard (key == field)
  return (p,rest)

/-- All repeated operands must refer to the same descriptors. -/
private def comparison (ts : Tokens) : Option Block := do
  let (.outer dst,.symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
  let (x,.symbol "==" :: ts) ← member "len" ts | none
  let (y,.symbol "&&" :: .symbol "(" :: .symbol "!" :: ts) ← member "len" ts | none
  let (empty,.symbol "||" :: .name "memcmp" :: .symbol "(" :: ts) ← member "len" ts | none
  let (left,.symbol "," :: ts) ← member "data" ts | none
  let (right,.symbol "," :: ts) ← member "data" ts | none
  let (count,.symbol ")" :: .symbol "==" :: .number 0 :: .symbol ")" :: .symbol ";" :: ts) ← member "len" ts | none
  guard (x = empty ∧ x = left ∧ x = count ∧ y = right)
  let (target,[]) ← Scalar.Parser.jump ts | none
  return .equal dst x y target

def parseBlock (reg : Declarations.Registry) (w : Worker) (tokens : Tokens) : Option Block := do
  if let some f := Parser.fragment tokens then
    if let some op := (infer reg w f).bind (compile · f) then return .object op
  parsePlain tokens <|> comparison tokens

structure Support where
  registry : Declarations.Registry
  references : References
  helpers : List Cleanup.Definition

def support (ds : List String) : Support :=
  let reg := Declarations.registry ds
  ⟨reg,references ds,Cleanup.parse reg ds⟩

structure Code extends Support where
  signed : Bool
  worker : Worker
  blocks : List (String × Option Block)

def Code.fetch (c : Code) (label : String) := (c.blocks.lookup label).join

def build (ctx : Support) (signed : Bool) (w : Worker) : Code :=
  ⟨ctx,signed,w,w.blocks.map (fun (l,tokens) => (l,parseBlock ctx.registry w tokens))⟩

def parseWith (ctx : Support) (text : String) :=
  (Parser.typedWorker text).map fun (signed,w) => build ctx signed w

def parse (u : TranslationUnit) (name : String) :=
  u.definitions.findSome? fun text => (parseWith (support u.declarations) text).filter (·.worker.name == name)

def test (vars : Vars) (values : Slots) (e : Expr) :=
  (e.eval (lookup vars values)).map (fun n => n.val != 0)

def possible (vars : Vars) (values : Slots) : Option Expr → Option Bool
  | none => some true
  | some e => test vars values e

def loadByte (v : View) (m : Memory) (i : UInt64) : Option UInt8 := do
  let data ← m[v.region]?
  data.data[v.start.toNat+i.toNat]?

def access (vars : Vars) (values : Slots) (m : Memory) (bases : Bases)
    (t : Views.Transfer) (cond_ : Option Expr) : Option Frame := do
  unless ← possible vars values cond_ do return ⟨← t.failure,values,m⟩
  let v ← descriptor vars values t.view
  let i ← (env vars values bases).word t.index
  match t.action with
  | .load p =>
    let b ← loadByte v m i
    return ⟨t.success,← put vars values p b.toNat,m⟩
  | .store src =>
    guard (kind vars t.view == some "vv_mutbytes")
    let value ← (env vars values bases).word src
    return ⟨t.success,values,← Views.Packed.store Views.Packed.portable (ptr v) m i 0 .u8 value⟩

/-- Unequal lengths and empty ranges bypass memcmp. Otherwise both
    complete ranges must be readable, including the final octet. -/
def equalBytes (m : Memory) (a b : View) : Option Bool := do
  let n := a.length.toNat
  if n ≠ b.length.toNat then return false
  if n = 0 then return true
  let x ← m[a.region]?
  let y ← m[b.region]?
  guard (a.start.toNat + n ≤ x.size ∧ b.start.toNat + n ≤ y.size)
  return (List.range n).all fun i => x[a.start.toNat + i]! == y[b.start.toNat + i]!

def Block.eval (vars : Vars) (values : Slots) (m : Memory) (bases : Bases) : Block → Option Status
  | .ret ok => some (.returned ok values m)
  | .jump label => some (.running ⟨label,values,m⟩)
  | .assign p x label => do
    let n ← x.eval (lookup vars values)
    return .running ⟨label,← put vars values p n.val,m⟩
  | .equal p left right label => do
    let same ← equalBytes m (← descriptor vars values left) (← descriptor vars values right)
    return .running ⟨label,← put vars values p (if same then 1 else 0),m⟩
  | .branch t y n => do
    let flag ← test vars values t
    return .running ⟨if flag then y else n,values,m⟩
  | .byte cond_ t => (Machine.access vars values m bases t cond_).map .running
  | .packed t => (Machine.packed Views.Packed.portable vars values m t).map .running
  | .fragment f => Machine.fragment vars values m f
  | .object cmd => (Machine.object vars values bases m cmd).map .running

def step (code : Code) (base : Bases) (f : Frame) :=
  ((code.fetch f.label).bind (Block.eval code.worker.vars f.slots f.heap base)).getD .undefined

def execute (code : Code) (base : Bases) : Nat → Frame → Status
  | 0,f => .running f
  | n+1,f => match step code base f with
    | .running f => execute code base n f
    | out => out

def initial (code : Code) (s : Slots) (m : Memory) : Frame :=
  ⟨code.worker.entry,s ++ Array.replicate code.worker.locals.length none,m⟩

def run (u : TranslationUnit) (name : String) (base : Bases) (fuel : Nat) (s : Slots) (heap : Memory) : Status :=
  match parse u name with
  | none => .undefined
  | some w => execute w base fuel (initial w s heap)

end Vive.C.Objects.Machine
