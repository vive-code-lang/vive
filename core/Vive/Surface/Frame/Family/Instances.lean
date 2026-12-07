-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output
import Vive.Surface.Frame.Family.Collection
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

/-- Declaration loops share collection lookup and binder shadowing. At module
    scope a row may instantiate a named family. Inside the family each rendered
    declaration belongs to the defining source and can contain further loops. -/
structure Writer where
  codes : Codes
  path : String
  mask : Nat → Bool
  put : Substring → FamilyBody → Substitution.Bindings → Nat → Buffer → Except String Buffer
  check : FamilyBody → Except String Unit := fun _ => pure ()
  site : Option Nat := none

mutual
  def selections (w : Writer)
      (b : StaticBlock) (parent : Substitution.Bindings) (out : Buffer) : Except String Buffer :=
    b.family.rows.foldlM (init := out) fun s row =>
      let values := row.map fun v => parent.getD v v
      let env := parent.insertMany (Substitution.columns b.family.names values)
      selectionRows w b.body env 0 s
  partial_fixpoint

  def selectionRows (w : Writer)
      (body : FamilyBody) (env : Substitution.Bindings) (i : Nat) (out : Buffer) : Except String Buffer := do
    if i ≥ body.rows.size then return out
    let head := directive body w.mask i
    let number := body.first+i+1
    if FamilyDirective.selection head then
      let sub ← nested w.codes w.path body env i
      w.check sub.body
      let result ← selections w sub env out
      selectionRows w body env (sub.body.stop-body.first) (result.selectMode (w.site.getD number) out.arithmetic)
    else
      let next ← w.put head body env i out
      selectionRows w body env (i+1) next
  partial_fixpoint
end

/-- A declaration-margin loop needs the collection prefix from its use site. -/
def needsCollections (u : DeclarationFamily.Use) : Bool :=
  let f := u.family
  f.body.any (fun row => FamilyDirective.selection (row.toSubstring.drop f.indent))

def namedSelection (codes : Codes) (u : DeclarationFamily.Use) (line : Nat) (out : Buffer) :
    Except String Buffer := do
  let f := u.family
  let first := f.firstLine-1
  let body : FamilyBody := ⟨first, first+f.body.size, f.indent, f.body, f.literal⟩
  let writer : Writer := {
    codes, path := f.file, mask := fun _ => false, check := Collection.validate f.file, site := some line
    put := fun _ body env i s => do
      let row ← body.expandRow f.file i env
      return s.add {row with origin := {row.origin with file := some f.file}}}
  let result ← selectionRows writer body u.bindings 0 (out.selectMode line f.arithmetic)
  return result.selectMode line out.arithmetic

def emit (codes : Codes) (path : String) (fs : DeclarationFamilies) (head : Substring)
    (body : FamilyBody) (env : Substitution.Bindings) (i : Nat) (out : Buffer) : Except String Buffer := do
  let row ← body.expandRow path i env
  if FamilyDirective.starts head "instantiate" then
    let number := body.first+i+1
    let use ← (DeclarationFamily.application path row.text number fs).mapError
      (LocatedMessage.locate (fun _ => some row.origin) (some path))
    if needsCollections use then namedSelection codes use number out else named use number out
  else return out.add row

def instances (codes : Codes) (path : String) (fs : DeclarationFamilies) (mask : Nat → Bool)
    (b : StaticBlock) (parent : Substitution.Bindings) (out : Buffer) : Except String Buffer :=
  selections {codes,path,mask,put := emit codes path fs} b parent out

end Vive.Surface.Frame.FamilyOutput
