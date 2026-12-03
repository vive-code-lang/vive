-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Motion.Syntax

namespace Vive.C.Objects.Motion
open Scalar (Place Expr Invocation)
open Scalar.Motion (Need Memo sources)
open Machine (Vars index)

structure Plan where
  label : String → String
  need : String → Need

def ordinary : Plan := ⟨id,fun _ => {}⟩

def localWord (vs : Vars) (p : Place) : Bool :=
  match p with
  | .field .. => false
  | _ => Machine.numeric vs p == some .u64

/-- Successful assignment initializes its destination. Copying a
    word also witnesses a prior initialization of the source. -/
def defines (vs : Vars) (dst : Place) (rhs : Expr) (key : Place) :=
  localWord vs key && (dst == key || (rhs == .load (.outer key) && index vs dst != index vs key))

private def establishes (vs : Vars) (r : Region) (b : Scalar.Block) (_ : String) (key : Place) :=
  match decode r b with
  | some (.plain (.atom (.assign dst rhs _))) => defines vs dst rhs key
  | _ => false

def propose (vs : Vars) (hot cold : Region) : Plan :=
  let plan := Scalar.Motion.propose hot.worker cold.worker
  let seeds := hot.worker.blocks.filterMap fun (l,b) => do
    let .save _ rhs _ ← decode hot b | none
    return (l,sources rhs)
  let required := Scalar.Motion.requirements hot.worker (establishes vs hot) seeds
  let need := fun l => Need.mk (required.getD l []) ((plan.need l).saved.filter fun m => hot.keys.contains m.key)
  ⟨plan.label,need⟩

abbrev Retains (stable fresh : Place → Prop) (before after : Need) :=
  (∀ x ∈ after.inputs, fresh x ∨ x ∈ before.inputs ∧ stable x) ∧
  (∀ m ∈ after.saved, m ∈ before.saved ∧ ∀ x ∈ sources m.expr, stable x)

abbrev Assigns (vs : Vars) (dst : Place) (val : Expr) := Retains
    (fun p => index vs dst ≠ index vs p) (fun p => defines vs dst val p = true)

abbrev Untouched (vs : Vars) (site : Invocation) (p : Place) :=
  ∀ arg ∈ site.args, arg.pointer = true → index vs arg.place ≠ index vs p

abbrev Lends (vs : Vars) (site : Invocation) := Retains (Untouched vs site) (fun _ => False)

abbrev Remembers (m : Memo) (before after : Need) :=
  sources m.expr ⊆ before.inputs ∧ after.inputs ⊆ before.inputs ∧
    ∀ x ∈ after.saved, x = m ∨ x ∈ before.saved ∧ m.key ≠ x.key

def Plan.call (p : Plan) (s : Invocation) := {s with yes := p.label s.yes, no := p.label s.no}

end Vive.C.Objects.Motion
