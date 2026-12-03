-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Layout
import Vive.Compiler.ValueABI.Rules
import Vive.Compiler.ValueABI.Codec

/-! Check the exported package input range list against the signature
in its nominal type environment. The package may refine the inputs in
its wrapper, so the worker can start with an established precondition. -/

namespace Vive.Compiler.ValueABI
open Package (WordContract)
open Surface (TypeEnv FunctionType)
open Contracts

deriving instance DecidableEq for WordContract

structure PackageInput (types : TypeEnv) (name : String) (rs : List WordContract) where
  fn : FunctionType
  declaration : types.signatures[name]? = some fn
  shape : Shape
  parameters : Fields types (fn.params.toList.map Prod.snd) shape
  rules : rs = shape.ranges "entry" [] 0

def packageInput (types : TypeEnv) (name : String) (rs : List WordContract) :
    Except String (PackageInput types name rs) := do
  match lookup : types.signatures[name]? with
  | none => throw s!"no logical signature for {name}"
  | some fn =>
    let ⟨shape,params⟩ ← parameterShape types fn.params
    if rules : rs = shape.ranges "entry" [] 0 then return ⟨fn,lookup,shape,params,rules⟩
    throw s!"entry ranges for {name} differ from the declared word layout"

namespace PackageInput
variable (c : PackageInput types name rs)
include c

/-- Every range addresses a declared input. The tag and interval
constants fit the exact-width unsigned C literals. -/
theorem sites : within c.shape.width rs := by
  rcases c with ⟨fn,_,s,params,rfl⟩
  exact s.ranges_ok params.valid (by simp [guardBounds]) (by simp)

theorem checked (given : supplied w a c.shape.width) :
    rs.any (fun r => !(r.accepts a)) = false ↔ c.shape.legal w 0 := by
  rcases c with ⟨fn,_,s,params,rfl⟩
  exact s.package_accepts params.valid given

theorem canonical (given : supplied w a c.shape.width) :
    rs.any (fun r => !(r.accepts a)) = false ↔ ∃ value,
      c.shape.encode? value = some (window w 0 c.shape.width) := by
  rw [c.checked given,c.shape.legal_iff c.parameters.valid]
  exact ⟨fun ⟨x,h⟩ => ⟨x,h.serialize⟩,fun ⟨x,h⟩ => ⟨x, Shape.encode_sound h⟩⟩

end PackageInput
end Vive.Compiler.ValueABI
