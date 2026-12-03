-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def provider (calls : Calls) (caller : Surface.CheckedFunction) (script : Frame.Script) (types : Surface.TypeEnv) (sig : Surface.FunctionType)
    (loans : List Loan) : Result Scalar := do
  let (args,_) ← inputs caller types sig (some (← order sig script.frame)) loans
  interpret calls script args (packed types sig.result script.frame)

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

def supplied (f : Surface.Frontend) (env : Declarations) : Contracts :=
  let raw := targets f
  let nested := fromScripts env.script env.scope.procs.length
  fun owner name loans => do
    let fn ← findFunction f.checked owner
    let key ← raw[name]?
    let sig ← f.checked.types.signatures[name]?
    let script ← (env.script key).toOption
    (provider nested fn script f.checked.types sig loans).toOption

private def framedScript (p : Core.Checked) (source : Frame.Source) (n : String) := do
  let proc ← p.procedure n
  Frame.readScript source p n proc.decl.origin

private def script (c : Catalog) (p : Core.Checked) (env : Thunk Declarations) (key : String) : Result Frame.Script := do
  match ← c key with
  | some (.framed s) => framedScript p s key
  | none => env.get.script key
  | some (.value _) => throw "expected a declared service"

def read (c : Catalog) (p : Core.Checked) (env : Thunk Declarations) (owner name : String) (loans : List Loan) : Result Scalar := do
  let .value s ← c.retained owner | throw "expected a value caller"
  let some ty := s.types.signatures[name]? | throw s!"missing signature for '{name}'"
  let nested := fromScripts (script c p env) p.procs.length
  if let some plan := s.providers[name]? then
    let key := (s.resolve plan.callee).getD plan.callee
    return ← provider nested s.fn (← script c p env key) s.types ty loans
  let some key := s.names[name]? | throw s!"missing local procedure '{name}'"
  let body ← script c p env key
  let (args,count) ← inputs s.fn s.types ty none loans
  let shape ← Shape.read s.types ty.result
  let layout := s.layouts[name]?.bind (Encoding.ofLayout · |>.toOption)
  let ret := match layout with
    | some (.split l) => fun ok =>
      let edge := l.edge ok
      .ok (publish shape edge.tag.toNat (edge.fields.map (fun k => slot (count+k))))
    | _ => projected shape (List.range' count shape.width)
  interpret nested body args ret

def declared (c : Catalog) (p : Core.Checked) : Contracts :=
  let env := Thunk.mk fun _ => Declarations.ofProgram p
  fun owner name loans => (read c p env owner name loans).toOption

end Services

end Vive.Compiler.Correspondence.Lexical
