-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Objects
import Vive.Core.Check.SlotType
import Vive.Core.Foreign.Parameters
import Vive.Core.Foreign.Storage
import Vive.Core.Result.Lists
import Vive.Identifier

/-! Open interface slots must admit the declared transfer, edit or loan
    through a C method table. -/
namespace Vive.Core.Check

/-- Record names and field layouts stay the same after dependency ordering. -/
def RecordScope.methodChecks (s : RecordScope rs) (objects : ObjectShape.Admissions rs) : SlotChecks s.ordered :=
  let bits := objects.validator
  { record := ⟨s.index.val, fun _ => by rw [s.index.lookup_eq,s.checked.lookup,findDecl?_eq]⟩
    product := ⟨bits.val, by
      rw [bits.property]
      funext t
      simp only [ObjectShape.allBitsValid,ObjectShape.ofType_lookup s.checked.lookup]⟩ }

def methodSlot (types : SlotChecks records) (ty : Ty) (mode : MethodMode) : Result Unit := do
  let find := types.record.val
  if Foreign.isStore ty || (Foreign.receiverStore? (ty,mode)).isSome then
    let store := ty.referent
    validType find [] false store
    unless (store.collectParams (Ty.dropStepWith find)).isSome do throw "open stores require disposable residents"
    return ()
  let loan := (Foreign.receiverLoan? (ty,mode)).isSome
  if mode != .edit && ty == .slice .bytes then return ()
  if ty.isBorrowed && mode == .output && !loan then
    throw "return a shared ref<T> or slice<T> borrowed from the receiver"
  let obj := match ty with | .ref e | .slice e | .view true e => e | t => t
  if mode == .edit && !(ty matches .named .. | .view true _) then
    throw "open edits require a mobile owner, C product, mutable typed view, slot store or buffer"
  if ty.isTypedView && mode != .edit then throw "an open mutable view requires edit"
  unless ty.isByteView do
    validType find [] false obj
    if (Foreign.privateCarrier? find (ty,mode)).isSome then
      unless Foreign.admitsOwner records obj types.record && !Foreign.admitsSnapshot records obj types.record do
        throw (Foreign.ownerRefusal records obj)
      return ()
    if Foreign.sharedInterface find ty then return ()
    let unrestricted ← types.product.val obj
    if loan && !unrestricted then throw "an open loan result requires unrestricted elements"
    if mode == .edit && !unrestricted then throw "open edits require unrestricted elements"

def checkMethods (types : SlotChecks records) (r : Record) : Result Unit := do
  Identifier.distinct "interface member" (r.vtable.map Prod.fst) (fun n => s!"{r.name}.{n}")
  r.vtable.forM fun m => do
    unless Identifier.valid m.1 do throw s!"invalid open interface method name '{m.1}' in '{r.name}'"
    m.2.forM fun slot =>
      (methodSlot types slot.1 slot.2).mapError fun why =>
        s!"'{r.name}.{m.1}' ({slot.1.spelling}): {why}"

/-- Each slot of an admitted interface member satisfies its type and mode rules. -/
theorem method_checked {types : SlotChecks records} (ok : checkMethods types r = .ok ()) (member : m ∈ r.vtable)
    (slot : s ∈ m.2) : methodSlot types s.1 s.2 = .ok () := by
  obtain ⟨_,_,methods⟩ := Result.bind_ok ok
  have checked := Result.forM_ok methods member
  split at checked <;> try contradiction
  obtain ⟨_,_,slots⟩ := Result.bind_ok checked
  have passed := Result.forM_ok slots slot
  exact Result.of_mapError passed

end Vive.Core.Check
