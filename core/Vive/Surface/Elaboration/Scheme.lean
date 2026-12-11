-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Bodies
import Vive.Surface.Elaboration.Templates

/-! Check the numeric requirements of a single package scheme. -/

namespace Vive.Surface.Elaboration

def NumericTemplate.rigid (t : NumericTemplate) := Ty.named s!"numeric parameter '{t.binder.text}'"

/-- A transported scheme has one numeric binder and no callee environment.
    Check with a fresh rigid identity distinct even from intrinsic Bool. Only
    requirements escape this pass. Closed instances use the original source. -/
def schemeWork (path : String) (source : ParsedModule) (d : Decl) : Except String (Work × Ty) := do
  let templates ← Templates.collect #[(path,source)] {} (.ofList [d.name.text])
  let scheme := templates.get! d.name.text
  unless (← Templates.calls {} scheme templates.contains).isEmpty do
    failAt path d.name.toSite "S_UNSUPPORTED" "package schemes cannot depend on helper procedures"
  let binder := scheme.rigid
  let decl ← Templates.instantiate scheme binder d.name.text
  let .function fn := decl.value | unreachable!
  return (⟨path,decl,fn,source.statementHeads⟩, binder)

def checkScheme (path : String) (source : ParsedModule) (d : Decl) : Except String NumericRequirements := do
  let (w,binder) ← schemeWork path source d
  let checker ← prepare #[w] {} {}
  let (_,q) ← Pass.finish w.solveBody {checker.problem with binder? := some binder}
  unless q.needs.possible do
    failAt path d.name.toSite "S_TYPE" s!"no numeric domain satisfies the requirements of {d.name.text}"
  return q.needs

end Vive.Surface.Elaboration
