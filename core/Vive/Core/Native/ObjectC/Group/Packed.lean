-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Scope
import Vive.Core.Native.ViewC.Group.Access
import Vive.Core.Native.ViewC.Packed
import Vive.Core.Native.ScalarC.Words

namespace Vive.Core.Native.ObjectC.Group
open ObjectC.Machine (Scope)
open ViewC.Group (AccessPlan)
open ViewC.Packed (room large either branch)

def field (bounds size : Bool) (ctx : Scope) (t : C.Views.Packed) (no : Nat) : Core.Op → Prop
  | .byteLoad dst src idx l =>
    t.layout = l ∧ ctx.kind src = .view 1 ∧ ctx.home src = some t.view ∧
      ctx.words.arg idx = some t.index ∧ (ctx.destination dst l).map C.Views.Transfer.Action.load = some t.action ∧
      t.refusal = branch (room bounds t.view idx l) no
  | .byteStore dst idx val l =>
    t.layout = l ∧ ctx.kind dst = .view 1 ∧ ctx.home dst = some t.view ∧
      C.Objects.Machine.kind ctx.vars t.view = some "vv_mutbytes" ∧ ctx.words.arg idx = some t.index ∧
      (ctx.mixedWords.arg val).map C.Views.Transfer.Action.store = some t.action ∧
      t.refusal = branch (either (room bounds t.view idx l) (large size l)) no
  | _ => False

instance : Decidable (field b s ctx t n op) := by unfold field; split <;> infer_instance

abbrev fullField (bounds size : Bool) (ctx : Scope) (t : C.Views.Packed) (y n : Nat) (op : Core.Op) :=
  t.success = C.label y ∧ t.displacement = 0 ∧ t.shift = 0 ∧ field bounds size ctx t n op

/-- Resolve the actual pointer, layout, operand and status test.
    Omitting a test requires a bound derived from the selected
    root's incoming windows or an intraprocedural analysis. -/
abbrev permitted (plan : AccessPlan p root q) (ctx : Scope) (pc : Nat) (t : C.Views.Packed)
    (y n : Nat) (op : Core.Op) :=
  ∃ bounds size, fullField bounds size ctx t y n op ∧
    (bounds = false → plan.position pc op) ∧ (size = false → plan.fits pc op)

abbrev ensured (plan : AccessPlan p root q) (pc : Nat) (op : Core.Op) :=
  (op matches .byteLoad .. | .byteStore ..) ∧ plan.position pc op ∧ plan.fits pc op

def decided? (plan : AccessPlan p root q) (pc y n : Nat) : Core.Op → Option Nat
  | .cmp f x z => ScalarC.Workers.decided plan.stored pc f x z y n
  | _ => none

def avoids (plan : AccessPlan p root q) (dst pc : Nat) : Instr → Prop
  | .step op y n => (y ≠ dst ∧ (n ≠ dst ∨ ensured plan pc op)) ∨ (decided? plan pc y n op).any (· != dst)
  | .jump l => l ≠ dst
  | .fault | .ret _ => True

instance : Decidable (avoids plan dst pc ins) := by unfold avoids; split <;> infer_instance

/-- A destination can lose its label if every incoming edge is
    excluded by a checked packed access or a decided comparison. -/
abbrev excluded (plan : AccessPlan p root q) (dst : Nat) :=
  dst ≠ 0 ∧ ∀ row ∈ q.code.toList.zipIdx, avoids plan dst row.2 row.1

theorem predecessor {plan : AccessPlan p root q} (h : excluded plan dst) (read : q.code[pc]? = some i) :
    avoids plan dst pc i :=
  h.2 (i,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using read))

end Vive.Core.Native.ObjectC.Group
