-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Refs
import ViveProofs.Surface.Rewrite.Arrays

/-! The declared fields of a nominal product or variant keep
    their names and order as each type reference is resolved.
    A resource finalizer names a procedure in its source scope. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

open Environment.Declarations (syntaxType Value)
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface.Rewrite (mapM_ok)

def leaf (g) (u) := reshape (nominal g u)

def memberType (g : ModuleGraph) (u : UnitSource) (p : String × Ty) := (p.1,leaf g u p.2)
def payload (g : ModuleGraph) (u : UnitSource) (p : String × Array Ty) := (p.1,p.2.map (leaf g u))

def relabel (g : ModuleGraph) (u : UnitSource) (v : Value) : Value :=
  let label := fun n => canonical g u.parsed.name.text n true
  match v with
  | .domain n a b => .domain (label n) a b
  | .record n fs => .record (label n) (fs.map (memberType g u))
  | .sum n vs => .sum (label n) (vs.map (payload g u))
  | .resource n f => .resource (label n) (f.map (address g u false))

def field (p : Token × TypeRef) := (p.1.text,syntaxType p.2)
def alternative (p : Token × Array TypeRef) := (p.1.text,p.2.map syntaxType)

theorem fields (binders : Matches s u) {fs : Array (Token × TypeRef)}
    (read : fs.mapM (fun (n,t) => do return (n,← typeRef (Names.collect g) s t)) = .ok out) :
    out.map field = (fs.map field).map (memberType g u) := by
  rw [Array.map_map]
  symm
  apply ((mapM_ok ..).mp read).map_eq
  rintro ⟨name,t⟩ r ok
  obtain ⟨_,next,last⟩ := bind_ok ok
  cases Except.ok.inj last
  simp [field,memberType,leaf,reference binders next]

theorem variants (binders : Matches s u) {vs : Array (Token × Array TypeRef)}
    (read : vs.mapM (fun (n,ts) => do return (n,← ts.mapM (typeRef (Names.collect g) s))) = .ok out) :
    out.map alternative = (vs.map alternative).map (payload g u) := by
  rw [Array.map_map]
  symm
  apply ((mapM_ok ..).mp read).map_eq
  rintro ⟨name,ts⟩ r ok
  obtain ⟨ys,next,last⟩ := bind_ok ok
  cases Except.ok.inj last
  change (_, (ts.map syntaxType).map (leaf g u)) = (_,ys.map syntaxType)
  rw [Array.map_map]
  exact congrArg (Prod.mk _) (((mapM_ok ..).mp next).map_eq (fun _ _ h => (reference binders h).symm))

theorem finalizer (binders : Matches s u) {fn : Option Token}
    (read : fn.mapM (functionName (Names.collect g) s) = .ok out) :
    out.map Token.text = (fn.map Token.text).map (address g u false) := by
  rw [Option.map_map]
  exact optional (fun _ _ ok => callable binders ok) read

end ViveProofs.Effects.Link.Directory
