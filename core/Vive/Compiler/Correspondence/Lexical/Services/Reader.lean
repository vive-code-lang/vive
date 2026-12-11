-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Compiler.Correspondence.Catalog
import Vive.Compiler.Correspondence.FrameReader
import Vive.Compiler.Correspondence.Lexical.Module
import Vive.Compiler.Correspondence.Lexical.Services.Exits
import Vive.Compiler.Correspondence.Lexical.Services.Contract
import Vive.Compiler.Correspondence.Lexical.Services.Body

/-! Bind a supplied protocol to the original retained value body. An
    automatic contract comes from declared source statements, resolved
    formal roles and type alternatives. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

structure Declarations where
  scope : Core.Program
  methods : Core.MethodTable

def Declarations.ofProgram (p : Core.Checked) : Declarations :=
  ⟨{records := p.records,procs := p.procs.map (·.decl)},p.methods⟩

def Declarations.script (d : Declarations) (key : String) : Result Frame.Script := do
  let some q := d.scope.procs.find? (·.name == key) | throw s!"missing declared provider '{key}'"
  Frame.scriptOf d.scope d.methods q q.origin

abbrev Answer := String → Frame.Script → Inputs → Return → Result Scalar

def provider (answer : Answer) (key : String) (caller : Surface.CheckedFunction) (script : Frame.Script) (types : Surface.TypeEnv) (sig : Surface.FunctionType)
    (loans : List Loan) : Result Scalar := do
  let (args,_) ← inputs caller types sig (some (← order sig script.frame)) loans
  answer key script args (packed types sig.result script.frame)

def target? (decl : Surface.Decl) : Option String :=
  match decl.value with
  | .function {body := .signature,..} => (decl.name.text.splitOn ".").getLast?
  | .function {body := .provider n args,..} => if args.isEmpty then some n.text else none
  | _ => none

def targets (f : Surface.Frontend) := Id.run do
  let mut keys : Std.HashMap String String := {}
  for (_,m) in f.units do
    for d in m.declarations do
      if let some n := target? d then keys := keys.insert d.name.text n
  return keys

abbrev Direct := Std.HashMap String String

def components (f : Surface.Frontend) (find : Scripts) (answer : Answer) (direct : Direct := {}) : Contracts :=
  let raw := targets f
  fun owner name loans => do
    let fn ← findFunction f.checked owner
    let sig ← f.checked.types.signatures[name]?
    if let some key := direct[name]? then
      let script ← (find key).toOption
      let (args,count) ← (inputs fn f.checked.types sig none loans).toOption
      let shape ← (Shape.read f.checked.types sig.result).toOption
      (answer key script args (projected shape (List.range' count shape.width))).toOption
    else
      let key ← raw[name]?
      let script ← (find key).toOption
      (provider answer key fn script f.checked.types sig loans).toOption

def supplied (f : Surface.Frontend) (env : Declarations) : Contracts :=
  components f env.script (fun _ => interpret (fromScripts env.script env.scope.procs.length))

private def framedScript (p : Core.Checked) (source : Frame.Source) (n : String) := do
  let proc ← p.procedure n
  Frame.readScript source p n proc.decl.origin

def script (c : Catalog) (p : Core.Checked) (env : Thunk Declarations) (key : String) : Result Frame.Script := do
  match ← c key with
  | some (.framed s) => framedScript p s key
  | none => env.get.script key
  | some (.value _) => throw "expected a declared service"

def lookup (s : Expression.Source) (name : String) : Option String :=
  match s.providers[name]? with
  | some plan => some ((s.resolve plan.callee).getD plan.callee)
  | none => s.names[name]?

def component (c : Catalog) (find : Scripts) (answer : Answer) (owner name : String) (loans : List Loan) : Result Scalar := do
  let .value s ← c.retained owner | throw "expected a value caller"
  let some ty := s.types.signatures[name]? | throw s!"missing signature for '{name}'"
  let some key := lookup s name | throw s!"missing local procedure '{name}'"
  let body ← find key
  if s.providers.contains name then
    return ← provider answer key s.fn body s.types ty loans
  let (args,count) ← inputs s.fn s.types ty none loans
  let shape ← Shape.read s.types ty.result
  let layout := s.layouts[name]?.bind (Encoding.ofLayout · |>.toOption)
  let ret := match layout with
    | some (.split l) => fun ok =>
      let edge := l.edge ok
      .ok (publish shape edge.tag.toNat (edge.fields.map (fun k => slot (count+k))))
    | _ => projected shape (List.range' count shape.width)
  answer key body args ret

def read (c : Catalog) (p : Core.Checked) (env : Thunk Declarations) :=
  let find := script c p env
  component c find (fun _ => interpret (fromScripts find p.procs.length))

def declared (c : Catalog) (p : Core.Checked) : Contracts :=
  let env := Thunk.mk fun _ => Declarations.ofProgram p
  fun owner name loans => (read c p env owner name loans).toOption

end Services

end Vive.Compiler.Correspondence.Lexical
