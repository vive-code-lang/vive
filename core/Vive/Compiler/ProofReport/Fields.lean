-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Value

namespace Vive.Compiler.ProofReport
open JsonOutput

/-- Project a field from the compiler's JSON object before rendering. -/
def field? (object_ : Value) (name : String) : Option Value := match object_ with
  | .object fields => fields.lookup name
  | _ => none

def verdict? (name : String) (rows : List (String × Value)) : Option Value :=
  (rows.lookup name).bind (field? · "status")

theorem missing_append {as_ bs : List (String × Value)}
    (a : as_.lookup key = none) (b : bs.lookup key = none) :
    (as_ ++ bs).lookup key = none := by
  simp [List.lookup_append,a,b]

theorem missing_map (values : List α) (tag : String) (show_ : α → Value)
    (different : key ≠ tag) :
    (values.map (fun x => (tag, show_ x))).lookup key = none := by
  induction values with
  | nil => rfl
  | cons x xs ih => simp [List.lookup,beq_eq_false_iff_ne.mpr different,ih]


end Vive.Compiler.ProofReport
