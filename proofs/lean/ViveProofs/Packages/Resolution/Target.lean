-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Type
import Vive.Core.Methods
import ViveProofs.Except
import ViveProofs.Packages.Resolution.Frame
import ViveProofs.Packages.Enumeration

/-! Contract of a selected implementation at the author’s type arguments. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Methods

def Callable (m dest : Proc) :=
  dest.nativeLeaf = none ∨ m.interfaceMember.isSome ∧ ∃ n, dest.nativeLeaf = some (.indirect n)

def ValidTypes (records : List Record) (b : MethodBinding) :=
  ∀ ty ∈ b.types, Typing.Formed (findDecl? records Record.name) b.params false ty

def Satisfies (records : List Record) (m : Proc) (vs : List (String × Ty)) :=
  ∀ k n, (k,n) ∈ Requirements.bounds m → k.check records ((Ty.var n).subst vs) = .ok ()

structure Fits (records : List Record) (b : MethodBinding) (m dest : Proc) : Prop where
  owner : m.isMethod ∨ dest.origin = b.origin
  family : b.params ≠ [] → m.interfaceMember ≠ none ∧ b.openArity = 0
  arity : dest.params.length = b.openArity + b.params.length
  ordinary : dest.isMethod = false
  callable : Callable m dest
  open_ : b.openArity ≠ 0 → dest.floatFamily = false ∧ dest.byteMap = none ∧ dest.tabulate = none
  formed : ValidTypes records b
  bounds : Satisfies records m (assignments b m dest)
  formals : formals m (assignments b m dest) = formals dest []
  grants : m.capabilities = dest.capabilities

private theorem callable_iff (m dest : Proc) :
    permittedLeaf m dest ↔ Callable m dest := by
  unfold permittedLeaf Callable
  cases dest.nativeLeaf
  · simp
  rename_i leaf
  cases leaf <;> simp

private theorem types_iff (names : Thunk (RecordIndex records)) (b : MethodBinding) :
    b.types.forM (Check.validType (fun n => Check.indexedRecord names.get.val n) b.params false) = .ok () ↔
      ValidTypes records b := by
  rw [visits]
  simp only [Check.validType_iff,Check.indexedRecord_option,RecordIndex.lookup_eq,ValidTypes]

private theorem bounds_iff (records : List Record) (m : Proc) (vs : List (String × Ty)) :
    Requirements.checkArguments records m vs = .ok () ↔ Satisfies records m vs := by
  rw [Requirements.checkArguments,visits]
  simp [Satisfies]

theorem fits {names : Thunk (RecordIndex records)}
    (hit : checkTarget names b m dest = .ok ()) : Fits records b m dest := by
  simp only [checkTarget,↓refused_bind,↓pure_bind] at hit
  split at hit
  case isFalse => cases hit
  rename_i owner
  split at hit
  case isTrue => cases hit
  rename_i family
  split at hit
  case isFalse =>
    split at hit
    case isTrue => cases hit
    split at hit <;> cases hit
  rename_i shape
  split at hit
  case isTrue => cases hit
  rename_i open_
  obtain ⟨_,valid,rest⟩ := Result.bind_ok hit
  obtain ⟨_,bounds,checked⟩ := Result.bind_ok rest
  split at checked <;> try contradiction
  rename_i agree
  obtain ⟨frame,grants⟩ := (frame_iff _ _ _).mp agree
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',callable_iff] at shape
  exact ⟨by simpa using owner,by simpa using family,shape.1.1,shape.1.2,shape.2,
    by simpa [and_assoc] using open_,(types_iff _ _).mp valid,(bounds_iff _ _ _).mp bounds,frame,grants⟩

end ViveProofs.Packages.Resolution
