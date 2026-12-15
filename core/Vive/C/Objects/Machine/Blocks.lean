-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Destructors
import Vive.C.Objects.Machine.Scoped
import Vive.C.Objects.Machine.Packed
import Vive.C.Views.Worker.Calls
import Vive.C.Views.Comparison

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

/-- Loan cleanup may lose its label and leave jumps after a transfer or return. -/
private def unreachableJumps (rest : Tokens) := (Scalar.TokenReader.many Scalar.Parser.jump rest).2.isEmpty

private def parsePlain : Tokens → Option Block
  | [.name "return",.name "true",.symbol ";",.name "return",.name "false",.symbol ";"] => some (.ret true)
  | .name "return" :: .name flag :: .symbol ";" :: rest => do
    guard ((flag == "true" || flag == "false") && unreachableJumps rest)
    return .ret (flag == "true")
  | tokens => do
    if let some (b,[]) := Views.Transfer.parseWith Block.byte tokens then return b
    if let some (t,[]) := Views.Packed.parse tokens then return .packed t
    let (f,rest) ← Scalar.Parser.fragment tokens
    guard (unreachableJumps rest)
    match f with
    | ⟨[],[],label⟩ => return .jump label
    | ⟨[],[.assign (.outer p) x],label⟩ => return .assign p x label
    | ⟨[],[.branch t y],n⟩ => return .branch t y n
    | _ => return .fragment f

private def comparison (ts : Tokens) : Option Block := do
  let (b,[]) ← Views.comparison Block.equal ts | none
  return b

private def byteWindow (w : Worker) (ts : Tokens) : Option Block := do
  let (b,yes,no,[]) ← Views.Call.Parser.byteWindow ts | none
  guard (kind w.vars b.dst == some (if b.edit then "vv_mutbytes" else "vv_bytes"))
  let some ⟨first,count,none⟩ := b.bounds? | none
  return .object (.window b.dst b.parent first count 1 1 .same yes no)

def parseBlock (reg : Declarations.Registry) (w : Worker) (tokens : Tokens) : Option Block := do
  if let some f := Parser.fragment tokens then
    if let some op := (infer reg w f).bind (compile · f) then return .object op
  -- A folded refusal jumps over a statement whose label was removed.
  if let some (dst,tail) := Scalar.Parser.jump tokens then
    if !tail.isEmpty && (parsePlain tail).isSome then return .jump dst
  parsePlain tokens <|> comparison tokens <|> byteWindow w tokens

structure Support where
  registry : Declarations.Registry
  references : References
  helpers : List Cleanup.Definition

def support (ds : List String) : Support :=
  let reg := Declarations.registry ds
  ⟨reg,references ds,Cleanup.parse reg ds⟩

/-- Declarations and cleanup helpers start at depth zero. References use every line. -/
private def readHeaders (ds : List String) : Support :=
  let blocks := ds.map (Source.splitFields · '\n')
  let starts := blocks.flatMap fun lines => Declarations.topLevel lines
  let reg := starts.filterMap Declarations.declaration?
  ⟨reg, blocks.flatMap referencesIn, starts.filterMap (Cleanup.definition? reg)⟩

@[csimp] private theorem support_eq : support = readHeaders := by
  funext ds
  simp only [support,readHeaders,Declarations.registry,references,Cleanup.parse,Declarations.readHeader,
    Cleanup.readHeader,List.flatMap_map,List.filterMap_flatMap,Function.comp_def]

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

def equalBytes (m : Memory) (a b : View) := Views.equalBytes m (ptr a) (ptr b)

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
