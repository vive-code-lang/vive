-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Value
import ViveProofs.Packages.Codec.Widths
import ViveProofs.Packages.Codec.Variants

namespace ViveProofs.Packages.Codec
open Lean (FromJson ToJson fromJson? toJson)
open Vive.Compiler.Package.TreeCodec
open scoped Vive.Compiler.Package.WordCodec

variant_codec Vive.IEEE.Precision
variant_codec Vive.IEEE.Binary
variant_codec Vive.IEEE.Comparison
variant_codec Vive.IEEE.Logical
variant_codec Vive.IEEE.InputKind
record_codec Vive.Memory.Span
variant_codec Vive.Memory.Mode
record_codec Vive.Memory.Loan
variant_codec Vive.Memory.Action
record_codec Vive.Memory.Instr

section
variable {α β : Type} [ToJson α]

def recursiveField (r : Reader α) (arg : α) (k : α → Option β) := (r.decode (toJson arg)).bind k
def ordinaryField [FromJson α] (arg : α) (k : α → Option β) := (fromJson? (toJson arg)).toOption.bind k

theorem ordinary_eq [FromJson α] [Roundtrip α] (arg : α) (k : α → Option β) : ordinaryField arg k = k arg := by
  rw [ordinaryField,Roundtrip.restored]; rfl

open Lean Meta Elab Tactic in
/-- Change the tag lookup to a sequence of the constructor’s payload reads.
    The recursive fields then use the induction hypotheses. -/
elab "tree_fields " reader:term : tactic => withMainContext do
  let some (_,_,rhs) := (← getMainTarget).eq? | throwError "expected decode equation"
  let value := rhs.appArg!
  let ty ← inferType value
  let r ← elabTerm reader none
  let ofField := fun (arg rest : Expr) => do
    if ← isDefEq (← inferType arg) ty then
      mkAppM ``recursiveField #[r,arg,rest]
    else
      mkAppM ``ordinaryField #[arg,rest]
  let lhs ← arguments ``some ofField value.getAppFn value.getAppArgs.toList
  let m ← (← getMainGoal).change (← mkEq lhs rhs)
  replaceMainGoal [m]
end

set_option maxRecDepth 2048 in
private theorem expression_read (e : Vive.IEEE.Expression) : expression.decode (toJson e) = some e := by
  induction e <;> rw [Reader.decode]
  all_goals tree_fields expression
  all_goals simp [ordinary_eq,recursiveField, *]

private theorem program_read (e : Vive.Memory.Program) : program.decode (toJson e) = some e := by
  induction e <;> rw [Reader.decode]
  all_goals tree_fields program
  all_goals simp [ordinary_eq,recursiveField, *]

private theorem shape_read (s : Vive.Core.ObjectShape) : shape.decode (writeShape s) = some s := by
  induction s using Vive.Core.ObjectShape.rec (motive_2 := fun fs => (fs.map writeShape).mapM shape.decode = some fs)
  case nil => rfl
  case cons t ts ht hs => rw [List.map_cons,List.mapM_cons,ht,hs]; rfl
  all_goals rw [Reader.decode,writeShape]
  case product n fs ih =>
    rw [← List.foldl_map, List.foldl_push, Array.empty_append]
    change (((fs.map writeShape).attach.mapM fun c => shape.decode c.val) >>= fun xs => some (Vive.Core.ObjectShape.product n xs)) = _
    rw [Vive.Core.Reference.ObjectCodec.attached,ih]; rfl
  case scalar t =>
    change ordinaryField t (fun x => some (Vive.Core.ObjectShape.scalar x)) = _
    rw [ordinary_eq]
  case array n t ih =>
    change ((shape.decode (writeShape t)) >>= fun x => some (Vive.Core.ObjectShape.array n x)) = _
    rw [ih]; rfl

instance : Roundtrip Vive.IEEE.Expression where
  restored x := by change expression.read (toJson x) = _; rw [Reader.read,expression_read]
instance : Roundtrip Vive.Memory.Program where
  restored x := by change program.read (toJson x) = _; rw [Reader.read,program_read]
instance : Roundtrip Vive.Core.ObjectShape where
  restored x := by change shape.read (writeShape x) = _; rw [Reader.read,shape_read]

end ViveProofs.Packages.Codec
