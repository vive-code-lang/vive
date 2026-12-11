-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Reference.ObjectCodec.Resolve
import Vive.Core.IR.Object.Proof

namespace Vive.Core.Native.ObjectC
namespace ABI
open Reference.ObjectCodec (parts Path Resolution)
open C.Objects.Declarations (Registry lookup)

def part (reg : Registry) (name : String) (i : Nat) : Option (String × Nat) := do
  let declaration ← lookup reg name
  match declaration.form with
  | .array ty count =>
    guard (i < count)
    let elem ← geometry reg ty
    return (ty,i*elem.size)
  | .record _ fields =>
    let member ← fields[i]?
    let off ← declaration.geometry.offsets[i]?
    return (member.type_,off)

theorem Physical.part (rep : Physical reg name s) (member : (parts s)[i]? = some (t,k)) :
    ∃ ty, ABI.part reg name i = some (ty,k) ∧ Physical reg ty t := by
  obtain ⟨bound,pair⟩ := List.getElem?_eq_some_iff.mp member
  cases rep with
  | scalar => simp [parts] at bound
  | @array _ ty n elem _ decl child =>
    simp [parts] at bound pair
    cases pair.1; cases pair.2
    exact ⟨ty,by simp [ABI.part,decl,guard,bound,child.geometry],child⟩
  | @record name a fs fields _ decl length each =>
    have left : i < fs.length := by simpa [parts,ObjectShape.product_offsets] using bound
    have right : i < fields.length := by omega
    have pair_ := List.getElem_mem (l := fs.attach.zip fields) (show i < (fs.attach.zip fields).length by simp; omega)
    rw [List.getElem_zip] at pair_
    have item := each _ pair_
    have shift : i < (ObjectShape.product a fs).layout.offsets.length := by rw [ObjectShape.product_offsets]; exact left
    simp only [parts,List.getElem_zip,Prod.mk.injEq] at pair
    refine ⟨fields[i].type_,?_,?_⟩
    · simp [ABI.part,decl,shift,right,pair.2]
    · simpa [pair.1] using item

def path (reg : Registry) (name : String) : List Nat → Option (String × Nat)
  | [] => some (name,0)
  | i::is => do
    let (child,off) ← part reg name i
    let (ty,k) ← path reg child is
    return (ty,off+k)

/-- Walking the C declaration tree follows the same ordinal route
    and reaches the same offset as the named source member. -/
theorem Physical.route (rep : Physical reg name s) (p : Path s is t k) :
    ∃ ty, path reg name is = some (ty,k) ∧ Physical reg ty t := by
  induction p generalizing name with
  | root => exact ⟨name,rfl,rep⟩
  | step pos _ ih =>
    obtain ⟨child,at_,node⟩ := rep.part pos
    obtain ⟨ty,tail,leaf⟩ := ih node
    exact ⟨ty,by simp [path,at_,tail],leaf⟩

theorem Physical.selected {route : Reference.ObjectCodec.Route} (rep : Physical reg name pr.parent) (r : Resolution rs outer target pr s route)
    (i : Nat) (fit : i < pr.count) :
    ∃ ty, path reg name (route.indices i) = some (ty,pr.offset+i*pr.layout.size) ∧ Physical reg ty s :=
  rep.route (r.element fit)

end ABI

end Vive.Core.Native.ObjectC
