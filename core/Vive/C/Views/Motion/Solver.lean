-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Loans
import Vive.C.Scalar.Motion.Layout

/-! Reuse the scalar expression-motion solver to propose word equations
    for byte workers. The checked obligations use the real declarations,
    writes, call operands and every outgoing edge of the byte program. -/
namespace Vive.C.Views.Motion
open Scalar (Place Expr)
open Scalar.Motion (Memo Need)

def variable_ (v : Variable) : Scalar.Variable :=
  ⟨if v.word32 then .u32 else .u64,v.name,v.mode.pointer⟩

private def declarations : Block → List Scalar.Variable
  | .calculation (.batch b) =>
    if b.start then b.writes.filterMap fun x => match x.key with
      | .name id => some ⟨.u64,id,false⟩
      | _ => none
    else []
  | _ => []

def transfer (dst : Place) (value : Expr) (target : String) : Scalar.Block :=
  .transfer ⟨[],[.assign (.outer dst) value],target⟩

/-- Project the operations used by the scalar demand solver. A compound
    byte operation contributes its outgoing labels to this proposal. -/
private def outline : Block → Scalar.Block
  | .calculation (.batch b) => .transfer ⟨[],b.writes.map Write.action,b.target⟩
  | .calculation (.saved u) => transfer u.dst (.load (.outer u.key)) u.target
  | .assign dst value target => transfer dst value target
  | .jump target => .transfer ⟨[],[],target⟩
  | .ret ok => .ret ok
  | b => match b.targets with
    | [] => .ret false
    | [l] => .transfer ⟨[],[],l⟩
    | l :: r :: _ => .call ⟨"",[],l,r⟩

private def skeleton (w : Worker) : Scalar.Worker :=
  {name := w.name,params := w.params.map variable_,locals := w.locals.map variable_ ++ w.blocks.flatMap (declarations ·.2),
   entry := w.entry,blocks := w.blocks.map fun (l,b) => (l,outline b)}

abbrev Plan := Scalar.Motion.Plan

def uses (w : Worker) := w.blocks.any fun (_,b) => b matches .calculation (.batch _) | .calculation (.saved _)

def propose (w : Worker) : Plan :=
  if uses w then
    let body := skeleton w
    Scalar.Motion.propose body body
  else { keys := [], need := fun _ => {}, label := id }

abbrev ordinary (vars : Vars) (p : Place) := (word? vars p).isSome ∧ ordinal p = none

def produces (vars : Vars) (p : Place) : Block → Prop
  | .assign dst .. => dst = p ∧ ordinary vars p
  | .calculation (.saved u) => u.dst = p ∧ ordinary vars p
  | _ => False

instance : Decidable (produces vars p b) := by unfold produces; split <;> infer_instance

def creates (vars : Vars) (n : Need) (m : Memo) : Block → Prop
  | .assign p e next =>
    ordinary vars p ∧ Scalar.Action.assign (.outer p) e = Scalar.Motion.bump p ((Scalar.Motion.amount? (.assign (.outer p) e)).getD 0) ∧
      Scalar.Motion.Renews (address vars) (transfer p e next) n m
  | .calculation (.saved u) => ordinary vars u.dst ∧ (ordinal u.key).isSome ∧ m = Scalar.Motion.Memo.copy u.key u.dst
  | _ => False

instance : Decidable (creates vars n m b) := by unfold creates; split <;> infer_instance

abbrev fixed (vars : Vars) (b : Block) (p : Place) := ¬Loans.touched vars b (address vars p)

abbrev Carries (vars : Vars) (b : Block) (n d : Need) :=
  (∀ p ∈ d.inputs, (p ∈ n.inputs ∧ fixed vars b p) ∨ produces vars p b) ∧
  (∀ m ∈ d.saved, (m ∈ n.saved ∧ ∀ p ∈ m.cells, fixed vars b p) ∨ creates vars n m b)

end Vive.C.Views.Motion
