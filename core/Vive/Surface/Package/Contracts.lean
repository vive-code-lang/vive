-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface

namespace Vive.Surface.Package

/-- The source declaration and the checked worker can use different
    parameter names. Their ordered nominal types, modes and result
    describe the same callable at the package boundary. -/
def checkTypes (path : String) (name : Token) (declared physical : FunctionType) : Result Unit := do
  if physical.params.size != declared.params.size then
    failAt path name.toSite "S_SIGNATURE" s!"shared contract for {name.text} requires {declared.params.size} parameters and the implementation supplies {physical.params.size}"
  if physical.modes != declared.modes then
    failAt path name.toSite "S_SIGNATURE" s!"{name.text} implementation access modes differ from its shared contract"
  unless physical.params.isEqv declared.params (fun x y => x.2 == y.2) do
    failAt path name.toSite "S_SIGNATURE" s!"{name.text} implementation parameter types differ from its shared contract"
  if physical.result != declared.result then
    failAt path name.toSite "S_SIGNATURE" s!"{name.text} implementation result differs from its shared contract"

/-- Resolve a loan position to the label in the shared declaration. -/
def Member.parentName? (member : Member) (loans : Array ResidentInput) (i : Nat) : Option String := do
  let loan ← loans.find? (·.residentInput == i)
  return (← member.params[loan.parentInput]?).name.text

def Member.checkInput (member : Member) (loans : Array ResidentInput) (path : String)
    (seen : Std.HashSet String) (param : ParamDecl × Nat) : Result (Std.HashSet String) := do
  let (p,i) := param
  if seen.contains p.name.text then failAt path p.name.toSite "S_DUPLICATE" "duplicate parameter in shared contract"
  if let some origin := p.origin then
    if member.parentName? loans i != some origin.text then
      failAt path origin.toSite "S_RESOURCE" s!"{p.name.text} implementation must borrow from its shared parent '{origin.text}'"
  return seen.insert p.name.text

def Member.checkImplementation (member : Member) (path : String) (shared : FunctionType) (physical : Option FunctionType)
    (loans : Array ResidentInput) : Result Unit := do
  let some actual := physical | failAt path member.name.toSite "S_SIGNATURE" "missing physical signature for shared contract"
  checkTypes path member.name shared actual
  discard <| member.params.zipIdx.foldlM (member.checkInput loans path) {}

end Vive.Surface.Package
