-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.ABI
import Vive.Compiler.Package.Image
import Vive.Core.Native.TableShape
import Vive.Core.Native.Arguments

/-! A link plan describes each native object and the inputs it reads.
    A recipe can be saved or rendered without reconstructing placement. -/
namespace Vive.Compiler.Package
open scoped TreeCodec
open Core Lean

deriving instance ToJson, FromJson for Native.TableShape, Native.RowImage

structure BoundEntry where
  symbol : String
  reborrow : List Nat
  exclusive : Bool
  deriving ToJson, FromJson

structure Export where
  name : String
  symbol : String
  host : Bool := true
  /-- A struct return names the public slots even if the worker uses positional formals. -/
  valueLabels : Option (List String) := none
  callSite : Bool := false
  /-- Positions of inputs supplied again at each bound call. -/
  boundCall : Option (List Nat) := none
  headerInline : Bool := false
  localBodies : Bool := false
  /-- The complete package index found no other user of this local worker. -/
  frameOnly : Option Bool := none
  deriving ToJson, FromJson

def Export.boundEntry? (e : Export) : Option BoundEntry :=
  if e.host then e.boundCall.map (fun indices => ⟨e.symbol, indices, e.frameOnly == some true⟩) else none

/-- Placement depends on the concrete graph, including shared helpers and
    symbols referenced by prebuilt objects. A slice keeps those boundaries. -/
structure Selection where
  roots : List String
  boundaries : List String
  selected : List String
  singleUses : List String
  bankRoots : List String
  deriving FromJson

structure LinkRequest where
  packages : List String
  exports : List Export
  trusted : List String := []
  optimize : Bool := true
  debugInfo : Option Bool := none
  sourceDirs : Option (List (String × String)) := none
  objectCalls : List (String × List String) := []
  /-- Local or separate entries for reached workers and native imports (symbol, name). -/
  workerEntries : Option (List (String × String)) := none
  executable : Option Bool := none
  archiveWorkers : List String := []
  separate : Option (List String) := none
  selection : Option Selection := none
  deriving FromJson

structure Node where
  source : Option String
  generatedTypes : List Ty
  providers : List String
  concrete : Bool
  privateWorker : Bool
  materialized : Bool
  /-- A store change can join or split a host group during incremental planning. -/
  stateTypes : List Ty
  /-- Crossing the header boundary requires replanning even with unchanged callees. -/
  changesStore : Bool
  directEntry : Bool
  carriesBanks : Bool
  saves : Bool
  calls : List String
  price : Option Nat
  deriving ToJson

/-- What another object can observe across this boundary. The syntax-level
    refusal fact is also used when rechecking a composed byte access. -/
structure Boundary where
  body : Body
  effects : CallSummary
  flags : Nat
  neverRefuses : Bool
  literal? : Option Native.TableShape := none
  rowImage? : Option Native.RowImage := none
  scalarWorker : Bool := false
  deriving ToJson

/-- Original checked code used only to compute a table. -/
structure Initializers where
  bodies : List Body
  records : List Record
  deriving ToJson, FromJson

/-- A native object owns its entry and local callees. Calls to other objects
    use their declared worker ABI. -/
structure Recipe where
  symbol : String
  root : String
  host : Bool
  freshBanks : Bool
  /-- Transitive ABI flags of the concrete root, before selecting local bodies. -/
  flags : Nat
  optimize : Bool
  debugDirs? : Option (List (String × String)) := none
  runtime : Bool
  bodies : List Body
  records : List Record
  /-- Editors of the local definitions, in inlineBodies for an embedded header. -/
  residents : List (String × ResidentCall)
  effects : List (String × CallSummary)
  imports : List String
  valueLabels : Option (List String) := none
  callSite : Bool := false
  boundCall : Option (List Nat) := none
  boundEntries : List BoundEntry := []
  directEntry? : Option LinkedWorker := none
  directCalls : List String := []
  literalReads : List (String × Native.TableShape) := []
  rowImages : List (String × Native.RowImage) := []
  inlineBodies : List Body := []
  initializers? : Option Initializers := none
  stateTypes : List Ty := []
  deriving ToJson, FromJson

structure UnitReads where
  bodies : List String
  boundaries : List String
  prices : List String := []
  frames : List (String × List Nat) := []
  /-- This sole host owns its worker independently of the shape of the body. -/
  ownsEntry : Bool := false
  /-- All eligible workers are opened under the common file policy. -/
  localCopies : Bool := false
  /-- A worker that cannot be substituted into its callers records the
      ordered calls and substitutions of its own opened definition. -/
  opened? : Option (List String × List String) := none
  deriving ToJson

structure LinkPlan where
  units : List Recipe
  reads : List String
  nodes : List (String × Node)
  facts : List (String × Boundary)
  uses : List (String × UnitReads)
  specialized : Bool
  bankRoots : List String
  singleUses : List String
  deriving ToJson

structure RecipeOptions where
  summaries : Std.HashMap String CallSummary := {}
  optimize : Bool := true
  debugDirs? : Option (List (String × String)) := none
  separate : Std.HashSet String := {}

def RecipeOptions.inlineCalls (options : RecipeOptions) := options.optimize && options.debugDirs?.isNone

/-- Share object boundaries and recipe choices across both planning stages. -/
structure LinkConfig where
  recipes : RecipeOptions := {}
  objects : Std.HashMap String (List String) := {}
  archive : Std.HashSet String := {}
  closed : Bool := false
  selection : Option Selection := none

def LinkRequest.options (r : LinkRequest) (units : List Unit) : RecipeOptions :=
  let effects := (units.flatMap (·.members)).filterMap fun m => m.effects.map (m.abi.symbol,·)
  let directories := if r.debugInfo == some true then some (r.sourceDirs.getD []) else none
  { summaries := .ofList effects
    optimize := r.optimize
    debugDirs? := directories
    separate := .ofList (r.separate.getD []) }

def LinkRequest.closed (r : LinkRequest) := r.executable == some true && r.optimize

def LinkRequest.config (r : LinkRequest) (units : List Unit) : LinkConfig :=
  { recipes := r.options units
    objects := .ofList r.objectCalls
    archive := .ofList r.archiveWorkers
    closed := r.closed
    selection := r.selection }

structure Units where
  recipes : List Recipe := []
  uses : List (String × UnitReads) := []
  symbols : Std.HashSet String := {}

def Units.add (units : Units) (recipe : Recipe) (reads : UnitReads) : Result Units := do
  if recipe.host && units.symbols.contains recipe.symbol then throw s!"duplicate export symbol '{recipe.symbol}'"
  return ⟨recipe :: units.recipes,(recipe.symbol,reads) :: units.uses,units.symbols.insert recipe.symbol⟩

def Units.emit (units : Units) (items : List α) (produce : α → Result (Recipe × UnitReads)) : Result Units :=
  items.foldlM (fun out x => do
    let (recipe,reads) ← produce x
    out.add recipe reads) units

/-- The linker assigns each computed array to one translation unit that
    already contains its initializer. A sole reader can keep it private. -/
abbrev RowOwners := Std.HashMap String (String × Bool)

/-- Native emission choices within an already planned object. -/
structure RenderPolicy where
  protect : Std.HashSet String := {}
  inlineWorkers : Std.HashMap String (Std.HashSet String) := {}
  frames : Native.BoundWorker.Frames := {}
  rows : RowOwners := {}
  sourceMembers : Std.HashSet String := {}
  masked : Std.HashSet String := {}
  productAliases : Std.HashMap String (List String) := {}
  providerAliases : Std.HashMap String (Std.HashMap String (List String)) := {}

/-- A resident operation can delegate to an additional callback. -/
def withResident (residents : Std.HashMap String ResidentCall) (name : String) (direct : List String) :=
  match residents[name]? with
  | some callback => direct ++ [callback.target]
  | none => direct

def dependencies (residents : Std.HashMap String ResidentCall) (q : CheckedProc) :=
  withResident residents q.decl.name (calls q)

/-- A packed image already has the allocated instructions and callback.
    Link selection needs no SSA or caller signatures. -/
def Body.dependencies (b : Body) (residents : Std.HashMap String ResidentCall) :=
  let direct := (b.decl.bodyFlow b.code).toOption.elim [] fun flow => flow.calls.map Prod.fst
  withResident residents b.decl.name direct

/-- Only an actual table definition can supply its backing data.
    An archived signature keeps the ordinary call protocol. -/
def literalWorker? (p : CheckedProc) : Option WordTable := do
  guard p.decl.linkageOrigin.isNone
  guard p.decl.nativeLeaf.isNone
  guard (p.code.size == 3 && (p.decl.args matches [_]))
  let .step (.lookup 0 words) 1 2 := p.code[0]! | none
  let .ret true := p.code[1]! | none
  let .ret false := p.code[2]! | none
  return words

/-- Name the providers actually compiled in this unit. A linked call
    stops here, even if its worker has further foreign dependencies. -/
def providerOrigins (bodies : List Body) (storage : List String := []) : List String := Id.run do
  let mut found := Std.HashSet.ofList storage
  for b in bodies do
    if b.decl.nativeLeaf matches some (.external _) then
      found := found.insert b.decl.origin
  return found.toList.mergeSort

/-- Keep a table provider reachable but stop before its initializer.
    Recipes retain the full checked graph for evaluation and edits. -/
def Recipe.runtimeMembers (r : Recipe) (done : String → Bool) (edges : String → List String) (coEntries : List String := []) :
    Result (Std.HashSet String) := do
  let live ← Analysis.Reachable.foldFromRoots (r.root :: coEntries) id
    (fun n => .ok (if done n then [] else edges n)) (fun _ _ => ()) ()
  return live.members

end Vive.Compiler.Package
