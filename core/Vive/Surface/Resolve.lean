-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Errors
import Vive.Surface.Resolve.Contracts
import Vive.Surface.Frame.SharedRecords

namespace Vive.Surface

/-- Original spelling, source coordinates and visibility remain available after names
    have been qualified across module boundaries. -/
structure Origin where
  moduleName : String
  name : String
  path : String
  label : String
  public : Bool
  deriving Inhabited, Repr

structure Linked where
  units : Array (String × ParsedModule) := #[]
  publicNames : Std.HashMap String String := {}
  origins : Std.HashMap String Origin := {}
  publicDeclarations : Std.HashSet String := {}
  deriving Inhabited

namespace Resolve

private def checkRoot (graph : ModuleGraph) (names : Names) (hasLibrary : Bool) : Except String Unit := do
  let root := names.modules.get! graph.root
  if names.qualifiedTypes && !hasLibrary then
    let external := graph.modules.find? fun u => u.parsed.declarations.any fun d =>
      match d.value with
      | .resource _ => true
      | .function f => (f.body matches .signature | .provider ..)
      | _ => false
    if let some u := external then
      for v in graph.modules do
        if let some fw := v.parsed.declarations.find? (fun d => d.value matches .function {body := .forwarding .., ..}) then
          Provider.required v.label fw.name.toSite "forwarding resource modules require an explicit checked Core library"
            (code := "S_UNSUPPORTED")
      -- The provider checker diagnoses prototype-only interfaces from their
      -- resolved types. An opaque resource needs a provider even without one.
      if let some owner := u.parsed.declarations.find? (fun d => d.value matches .resource _) then
        Provider.required u.label owner.name.toSite "resource modules require an explicit checked Core library"
  if graph.frames.isEmpty && !graph.hasValueFunctions && !Frame.hasPublicProduct root.unit.parsed then
    root.problem root.unit.parsed.name "S_ENTRY" "entry module has no function"

/-- Declaration collection precedes expansion of forwarding bodies and
    privatization of imported procedures. -/
structure Collected where
  linked : Linked := {}
  all : Declarations := {}
  forwards : Array String := #[]

def members (d : Decl) :=
  match d.value with | .projection fields _ => fields | _ => #[d.name]

def collectName (names : Names) (owner : Scope) (u : UnitSource) (d renamed : Decl)
    (s : Collected) (n : Token) : Collected :=
  let moduleName := u.parsed.name.text
  let symbol := names.canonical moduleName n.text (isType d.value)
  let origin : Origin := ⟨moduleName,n.text,u.path,u.label,d.isPublic⟩
  let exports := s.linked.publicDeclarations
  let roots := s.linked.publicNames
  {s with
    linked := {s.linked with
      origins := s.linked.origins.insert symbol origin
      publicDeclarations := if d.isPublic then exports.insert symbol else exports
      publicNames := if d.isPublic && moduleName == names.root && !isType d.value then roots.insert n.text symbol else roots}
    all := if names.qualifiedTypes then s.all.insert symbol ⟨renamed,owner⟩ else s.all}

def collectDeclaration (names : Names) (owner : Scope) (u : UnitSource)
    (state : Collected × Array Decl) (d : Decl) : Except String (Collected × Array Decl) := do
  let renamed ← if names.qualifiedTypes then declaration names owner d else pure d
  let forwards ← match renamed.value with
    | .function {body := .forwarding t _, ..} =>
      if names.qualifiedTypes then pure (state.1.forwards.push renamed.name.text)
      else owner.problem t "S_FORWARD" "forwarding requires an imported public function"
    | _ => pure state.1.forwards
  let next := (members d).foldl (collectName names owner u d renamed) {state.1 with forwards}
  return (next, state.2.push renamed)

def collectUnit (names : Names) (s : Collected) (u : UnitSource) : Except String Collected := do
  let owner := names.modules.get! u.parsed.name.text
  let (state,decls) ← u.parsed.declarations.foldlM (collectDeclaration names owner u) (s,#[])
  let units := state.linked.units.push (u.label,{u.parsed with declarations := decls})
  return {state with linked := {state.linked with units}}

def collectForwards (table : Declarations) (requests : Array String) (policy : ForwardPolicy := .derived) : Except String ForwardState :=
  requests.foldlM (resolveRequest policy table) {}

def replace (root moduleName : String) (expanded : ForwardState) (d : Decl) : Decl :=
  let d := forwardedDecl expanded d
  if (d.value matches .function _) && moduleName != root then {d with isPublic := false} else d

/-- Populate forwarding bodies and privatize functions in dependencies.
    The public declaration set still describes the original source. -/
def materialize (root : String) (expanded : ForwardState) (result : Linked) : Linked :=
  let units := result.units.map fun (path,m) =>
    (path,{m with declarations := m.declarations.map (replace root m.name.text expanded)})
  {result with units}

end Resolve

def linkGraph (graph : ModuleGraph) (hasLibrary := true) : Except String Linked := do
  let names := Resolve.Names.collect graph
  Resolve.checkRoot graph names hasLibrary
  let ⟨result,all,forwards⟩ ← graph.modules.foldlM (Resolve.collectUnit names) {}
  if !names.qualifiedTypes then return result
  for (_,m) in result.units do
    let s := names.modules.get! m.name.text
    let roles := Resident.candidates m.declarations
    for d in m.declarations do Resolve.checkContract all s roles d
  let expanded ← Resolve.collectForwards all forwards
  return Resolve.materialize graph.root expanded result

end Vive.Surface
