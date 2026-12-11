-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Lookup
import Vive.Core.IR.ObjectQueries
import Vive.Core.Typing.Type

/-! Formation of types in declared slots, generated slots and layout queries. -/
namespace Vive.Core.Check

def validTy (p : Program) := validType (findRecord p)

theorem validTy_iff (p : Program) :
    validTy p params localOK ty = .ok () ↔ Typing.Formed (findDecl? p.records Record.name) params localOK ty := by
  rw [validTy, validType_iff]
  have found : (fun n => (findRecord p n).toOption) = findDecl? p.records Record.name := by
    funext n
    unfold findRecord
    cases findDecl? p.records Record.name n <;> rfl
  rw [found]

def checkHostKind (p : Program) : HostView.Kind → Result Unit
  | .record name | .slice (.record name) => do
    let record ← findRecord p name
    unless record.isHostView do throw s!"'{name}' must name a borrowed host record"
  | .text | .slice .text => pure ()

def checkSlotType (p : Program) (params : List String) : Ty → Result Unit
  | .host kind => checkHostKind p kind
  | .span | .bytes | .mutbytes | .packedBytes .. | .slice .bytes => pure ()
  | .view _ t => do
    validTy p params false t
    ObjectShape.validate p.records t
  | .ref t | .slice t => validTy p params false t
  | t => validTy p params true t

end Vive.Core.Check
