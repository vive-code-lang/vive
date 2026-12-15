-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ElementCheck
import Vive.Core.Native.ObjectC.Machine.Integers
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

def fixedCell (q : CheckedProc) : Core.Op → Bool
  | .borrowCell _ src (.lit i) =>
    match (q.decl.slots[src]?.getD default).ty with
    | .array n _ | .ref (.array n _) => i.toNat < n
    | _ => false
  | _ => false

abbrev knownCell (sites : Array (Option ElementCheck.Claim)) (pc : Nat) :=
  sites[pc]?.join = some (.tested true)

def sliceCell (q : CheckedProc) : Core.Op → Bool
  | .borrowCell _ src _ => ((q.decl.slots[src]?.getD default).ty matches .slice _)
  | _ => false

abbrev knownBorrow (q : CheckedProc) (sites : Array (Option ElementCheck.Claim)) (pc : Nat) (op : Core.Op) :=
  knownCell sites pc ∨ (sites[pc]?.join = some .within ∧ sliceCell q op)

abbrev CellSites (q : CheckedProc) := Thunk { sites // sites = ElementCheck.sites q }

abbrev ensured (plan : AccessPlan p root q) (cells : CellSites q) (pc : Nat) (op : Core.Op) :=
  fixedCell q op ∨ ((op matches .borrowCell ..) ∧ knownBorrow q cells.get.val pc op) ∨
    (op matches .byteLoad .. | .byteStore ..) ∧ plan.position pc op ∧ plan.fits pc op

abbrev totalCast (op : IntOp) :=
  op.fn = .cast ∧ op.dst.lo ≤ op.src.lower ∧ op.src.upper ≤ op.dst.hi

def decided? (plan : AccessPlan p root q) (pc y n : Nat) : Core.Op → Option Nat
  | .cmp f x z => ScalarC.Workers.decided plan.stored pc f x z y n
  | .scalar _ (.integer op _ z) =>
    if Machine.ZeroDivisor op z then some n else if totalCast op then some y else none
  | _ => none

def avoids (plan : AccessPlan p root q) (cells : CellSites q) (dst pc : Nat) : Instr → Prop
  | .step op y n => (y ≠ dst ∧ (n ≠ dst ∨ ensured plan cells pc op)) ∨ (decided? plan pc y n op).any (· != dst)
  | .jump l => l ≠ dst
  | .fault | .ret _ => True

instance : Decidable (avoids plan cells dst pc ins) := by unfold avoids; split <;> infer_instance

/-- A destination can lose its label if every incoming edge is
    excluded by a checked access, a comparison, a total cast or a literal zero divisor. -/
abbrev excluded (plan : AccessPlan p root q) (cells : CellSites q) (dst : Nat) :=
  dst ≠ 0 ∧ ∀ row ∈ q.code.toList.zipIdx, avoids plan cells dst row.2 row.1

theorem predecessor {plan : AccessPlan p root q} (h : excluded plan cells dst) (read : q.code[pc]? = some i) :
    avoids plan cells dst pc i :=
  h.2 (i,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using read))

end Vive.Core.Native.ObjectC.Group
