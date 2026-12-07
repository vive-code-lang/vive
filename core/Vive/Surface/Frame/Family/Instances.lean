-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output
import Vive.Analysis.ResultOrder

namespace Vive.Surface.Frame.FamilyOutput
open scoped Vive.Analysis.ResultOrder

def directive (body : FamilyBody) (mask : Nat → Bool) (i : Nat) : Substring :=
  if mask (body.first+i+1) then "".toSubstring else (body.rows[i]!).toSubstring.drop body.indent

/-- Only directives written at the declaration margin can introduce
    another level. A substituted name never introduces a directive. -/
def composed (mask : Nat → Bool) (b : StaticBlock) : Bool := Id.run do
  for i in [:b.body.rows.size] do
    let row := directive b.body mask i
    if FamilyDirective.starts row "instantiate" || FamilyDirective.selection row then return true
  return false

/-- Read relative to the declaration margin, retaining the enclosing physical rows. -/
def nested (codes : Codes) (path : String) (body : FamilyBody) (env : Substitution.Bindings) (i : Nat) : Except String StaticBlock := do
  let lines := body.rows.map (·.drop body.indent)
  let origin := fun n => some ({number := body.first+n, changes := [⟨0,body.indent,0⟩]} : RowOrigin)
  let scope := Family.Scope.inRows codes env
  let b ← (StaticBlock.read path lines i (some scope)).mapError (LocatedMessage.locate origin (some path))
  let indent := body.indent + b.body.indent
  return ⟨b.family,{
    first := body.first+b.body.first,stop := body.first+b.body.stop,indent,
    rows := (body.rows.extract b.body.first b.body.stop).map (FamilyBody.visible indent)}⟩

def emit (path : String) (fs : DeclarationFamilies) (head : Substring)
    (body : FamilyBody) (env : Substitution.Bindings) (i : Nat) (out : Buffer) : Except String Buffer := do
  let row ← body.expandRow path i env
  if FamilyDirective.starts head "instantiate" then
    let number := body.first+i+1
    let use ← (DeclarationFamily.application path row.text number fs).mapError
      (LocatedMessage.locate (fun _ => some row.origin) (some path))
    named use number out
  else return out.add row

mutual
  def instances (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool)
      (b : StaticBlock) (parent : Substitution.Bindings) (out : Buffer) : Except String Buffer :=
    b.family.rows.foldlM (init := out) fun s row =>
      let values := row.map fun v => parent.getD v v
      let env := parent.insertMany (Substitution.columns b.family.names values)
      instanceRows codes path fs mask b.body env 0 s
  partial_fixpoint

  def instanceRows (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool)
      (body : FamilyBody) (env : Substitution.Bindings) (i : Nat) (out : Buffer) : Except String Buffer := do
    if i ≥ body.rows.size then return out
    let head := directive body mask i
    let number := body.first+i+1
    if FamilyDirective.selection head then
      let sub ← nested codes path body env i
      let result ← instances codes path fs mask sub env out
      instanceRows codes path fs mask body env (sub.body.stop-body.first) (result.selectMode number out.arithmetic)
    else
      let next ← emit path fs head body env i out
      instanceRows codes path fs mask body env (i+1) next
  partial_fixpoint
end

end Vive.Surface.Frame.FamilyOutput
