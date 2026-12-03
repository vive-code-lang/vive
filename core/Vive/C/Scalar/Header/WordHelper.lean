-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.SignedShift
import Vive.C.Scalar.Packed

/-! Link the full identifier at each call site to a checked declaration
    in the same translation unit. -/
namespace Vive.C.Scalar.WordHelper

def Matches (name : String) (fn : Kind) (text : String) : Prop :=
  match fn with
  | .shift w => SignedShift.Matches name w text
  | .packed op w => Packed.Matches name op w text

instance (name : String) (fn : Kind) (text : String) : Decidable (Matches name fn text) := by
  cases fn <;> unfold Matches <;> infer_instance

def Kind.resultType : Kind → String
  | .shift w => s!"int{w.bits}_t"
  | .packed .. => "uint64_t"

def resolves (decls : List String) (key : Key) : Bool :=
  decls.any fun text => text.startsWith s!"static inline {key.2.resultType} {key.1}(" &&
    decide (Matches key.1 key.2 text)

abbrev Linked (decls : List String) (refs : List Key) := refs.all (resolves decls) = true

theorem Linked.find (links : Linked decls refs) (member : (name,w) ∈ refs) :
    ∃ text ∈ decls, Matches name w text := by
  obtain ⟨text,mem,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp links _ member)
  exact ⟨text,mem,of_decide_eq_true (Bool.and_eq_true_iff.mp found).2⟩

end Vive.C.Scalar.WordHelper
