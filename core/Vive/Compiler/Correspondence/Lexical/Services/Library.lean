-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Labels
import Vive.Compiler.Correspondence.Lexical.Services.Bindings
import Vive.Compiler.Correspondence.Lexical.Services.Verifier

/-! Link the authored caller to labelled supplied declarations. Both
    sides have named formals and explicit result layouts. Selecting a
    physical procedure only proposes a candidate for validation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result Checked)
namespace Services

structure Library where
  contract : Contracts
  calls : String → List String
  bodies : String → Result Provider
  size : Nat

def indirect : Answer := fun name body args ret => do
  return args.bind (← invoke body.frame name args (List.range body.frame.args.length) [] (← ret true) (← ret false))

/-- Materialize the table once. Each declaration is read on demand and
    shared by contracts, reachability and body verification. -/
private def cached (names : List String) (read : String → Result α) : Analysis.NameIndex (Result α) :=
  let table := Std.HashMap.ofList (names.map fun n => (n,Thunk.mk fun _ => read n))
  ⟨fun n => (table[n]?).elim (.error s!"missing service '{n}'") Thunk.get⟩

def Library.supplied (f : Surface.Frontend) (env : Declarations) (direct : Direct := {}) : Library :=
  let keys := (targets f).insertMany direct.toList
  let names := env.scope.procs.map (·.name)
  let scripts := (cached names env.script).get
  let calls := fun n => (findFunction f.checked n).elim [] fun fn =>
    (Verifier.targets fn (keys[·]?)).filter fun k => (Scripts.native scripts k).isNone
  ⟨components f scripts indirect direct,calls,(cached names (Scripts.provider scripts)).get,names.length⟩

def Library.declared (catalog : Catalog) (input : Checked) : Library :=
  let keys := fun (owner : String) => match catalog.retained owner with
    | .ok (.value s) => Verifier.targets s.fn (lookup s)
    | _ => []
  let env := Thunk.mk fun _ => Declarations.ofProgram input
  let names := input.procs.map (·.decl.name)
  let scripts := (cached names (script catalog input env)).get
  let contract := fun n k ls => (component catalog scripts indirect n k ls).toOption
  let calls := fun n => (keys n).filter fun k => (Scripts.native scripts k).isNone
  ⟨contract,calls,(cached names (Scripts.provider scripts)).get,names.length⟩

end Services
namespace Borrowed
open Services (Library serviceKey serviceName?)

private def Definition.resolveServices (d : Definition) : Definition :=
  {d with resolve := fun n => if (serviceName? n).isSome then some n else d.resolve n}

private def extend (d : Program) (l : Library) : Program where
  find := fun n => match serviceName? n with
    | none => (d n).map Definition.resolveServices
    | some raw => ((l.bodies raw).toOption).map (·.defn)

def Program.includeLibrary (d : Program) (l : Library) := extend (d.supply l.contract) l

theorem Program.includeLibrary_origin {p : Program} (visible : serviceName? n = none) (hit : p.includeLibrary l n = some d) :
    ∃ fn, p n = some fn ∧ fn.decl.body.result = d.decl.body.result := by
  simp only [includeLibrary,extend,visible] at hit
  obtain ⟨_,found,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨fn,declared,rfl⟩ := Program.supply_iff.mp found
  exact ⟨fn,declared,rfl⟩

private def extendVerifier (p : Program) (v : Lexical.Verifier p) (lib : Library) : Lexical.Verifier (extend p lib) where
  read := fun n => do
    match e : serviceName? n with
    | none =>
      let (d,hint) ← v.read n
      return (⟨d.val.resolveServices,by simp [extend,e,d.property]⟩,hint)
    | some raw =>
      match h : lib.bodies raw with
      | .error why => throw s!"provider '{raw}': {why}"
      | .ok m => return (⟨m.defn,by simp [extend,e,h,Except.toOption]⟩,m.hints)
  calls := fun n => match serviceName? n with
    | some raw => (lib.bodies raw).toOption.elim [] (·.calls)
    | none => v.calls n ++ ((lib.calls n).filter (fun key => (p key).isNone)).map serviceKey
  size := v.size+lib.size
  plans := fun n => match (serviceName? n).bind (fun k => (lib.bodies k).toOption) with
    | some m => {encoding := .split m.exits}
    | none => v.plans n

def Verifier.library (p : Program) (v : Lexical.Verifier p) (lib : Library) : Lexical.Verifier (p.includeLibrary lib) :=
  extendVerifier _ (Verifier.supply p v lib.contract) lib

private def symbols (lexical : String → String) (named : Selection.Names) (k : String) :=
  (serviceName? k).elim (lexical k) (physical named)

def Program.components (f : Surface.Frontend) (env : Services.Declarations) (direct : Services.Direct := {}) :=
  (Program.ofModule f.checked).includeLibrary (.supplied f env direct)

def certifyComponents (f : Surface.Frontend) (env : Services.Declarations) (graph : Checked)
    (named : Selection.Names) (root target : String) (direct : Services.Direct := {}) (enabled := false) :
    Result (Certificate (Program.components f env direct) graph root target [] enabled) := do
  let p := Program.ofModule f.checked
  let (locals,providers) := Services.bindings f.graph.modules[0]!.path graph named
  let (v,sym) ← frontendVerifier f locals direct
  verify (Verifier.library p v (.supplied f env direct)) graph (symbols sym providers) root target [] enabled

def Program.library (cat : Catalog) (input : Checked) := (Program.catalog cat).includeLibrary (.declared cat input)

def certifyLibrary (cat : Catalog) (input : Checked) (graph : Checked) (named : Selection.Names) (key : String) :
    Result (Certificate (Program.library cat input) graph key key) :=
  verify (Verifier.library _ (catalogVerifier cat) (.declared cat input)) graph (symbols (physical named) named) key key

end Borrowed

namespace Services

def Scripts.format (find : Scripts) (name : String) :=
  (find.signature name).toOption.elim Encoding.packet fun sig => Encoding.split sig.exits

end Services
namespace Borrowed
open Services (Scripts serviceKey)

private def empty : Program := {find := fun _ => none}

private def emptyReader : Lexical.Verifier empty :=
  {read := fun _ => .error "missing declaration", calls := fun _ => [], size := 0}

private def suppliedBodies (find : Scripts) : Services.Library where
  contract := fun _ _ _ => none
  calls := fun _ => []
  bodies := Services.Scripts.provider find
  size := 0

def Program.providers (find : Scripts) := extend empty (suppliedBodies find)

abbrev ProviderProof (find : Scripts) (graph : Checked) (name target : String) :=
  Certificate (Program.providers find) graph (serviceKey name) target [] false false (Services.Scripts.format find name)

def certifyProvider (find : Scripts) (graph : Checked) (named : Selection.Names) (name : String)
    (target := physical named name) : Result (ProviderProof find graph name target) :=
  let reader := extendVerifier empty emptyReader (suppliedBodies find)
  verify {reader with size := graph.procs.length} graph (symbols id named) (serviceKey name) target
    (encoding := Services.Scripts.format find name)

theorem ProviderProof.source_iff (cert : ProviderProof find graph name target) :
    (∃ fuel log, ((Program.providers find).serial policy).evaluate fuel (serviceKey name) args mem = some (log,answer,final)) ↔
    emits graph cert.entry.proc policy args mem answer final (Services.Scripts.format find name) :=
  Certificate.evaluate_iff cert

end Borrowed

end Vive.Compiler.Correspondence.Lexical
