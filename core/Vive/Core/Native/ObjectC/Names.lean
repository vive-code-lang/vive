-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Selection
import Vive.Core.Native.ObjectC.Fields
import Vive.Core.Reference.ObjectCodec.Selection

namespace Vive.Core.Native.ObjectC
namespace ABI
open C.Objects.Declarations (Registry lookup)
open Reference.ObjectCodec (Names Declaration)

/-- The public field spelling in a generated C union. -/
def alias (s : String) := "field_" ++ (if Identifier.valid s then s else Identifier.component s)

def labels (reg : Registry) (type_ : String) : List String → Option (List Nat)
  | [] => some []
  | s :: ss => do
    let .record _ fields := (← lookup reg type_).form | none
    let i ← fields.findIdx? fun f => match f.spelling with
      | .indexed _ => f.alias == alias s
      | .named name => name == memberLabel s
    return i :: (← labels reg (← fields[i]?).type_ ss)

def ordinals (rs : List Record) (ty : Ty) : List String → Option (List Nat)
  | [] => some []
  | s :: ss => do
    let .named name args := ty | none
    let r ← rs.find? (·.name == name)
    let fs := r.fieldsAt args
    let i ← fs.findIdx? (·.name == s)
    return i :: (← ordinals rs fs[i]!.ty ss)

theorem selectedNames (h : Names rs ty names keys last) : ordinals rs ty names = some keys := by
  induction h with
  | root => rfl
  | field decl pos _ ih => simp only [ordinals,decl,pos,ih,pure,bind,Option.bind]

def Nominal (reg : Registry) (e : Emitter) : Op → Prop
  | .project _ src _ pr => match (types e).ty src with
    | .view _ ty => labels reg (e.layout.ctype ty) pr.path = ordinals e.graph.records ty pr.path
    | _ => False
  | _ => True

instance : Decidable (Nominal reg e op) := by unfold Nominal; split <;> (try split) <;> infer_instance

/-- Source names and public C field aliases select exactly the
    same ordinals used by the physical byte descriptor. -/
theorem Nominal.names (h : Nominal reg e (.project dst src idx pr))
    (decl : Declaration (types e) dst src pr) :
    labels reg (e.layout.ctype decl.outer) pr.path = some decl.route.fields := by
  simp only [Nominal,decl.input] at h
  exact h.trans (selectedNames decl.resolution.names)

end ABI

end Vive.Core.Native.ObjectC
