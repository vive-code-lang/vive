-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Loans
import Vive.C.Scalar.Motion.Layout

/-! Reuse the scalar expression-motion solver to propose word equations
    for byte workers. The checked obligations use the real declarations,
    writes, call operands and every outgoing edge of the byte program. -/
namespace Vive.C.Views.Motion
open Scalar (Place Expr)
open Scalar.Motion (Memo Need)

/-- Propose equations at the logical word width. A narrowed copy
    is checked for exact storage at the assignment that creates it. -/
def variable_ (v : Variable) : Scalar.Variable := ⟨.u64,v.name,v.mode.pointer⟩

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

private abbrev Table := Std.HashMap String (List Memo)
private abbrev Graph := Std.HashMap String Block

/-- Propagate the initial equations along control-flow edges. When
    two arms update the same induction variable, each starts from
    the equations at the branch. The latch must independently
    reestablish the equations at its continuation. -/
private def visit (vars : Vars) (rows : Graph) (joins : Std.HashMap String Bool) (scope : String) (initial : List Memo) :
    Nat → String → List Memo → List Memo → Table → Table
  | 0,_,_,_,seen => seen
  | fuel+1,label,saved,copies,seen => Id.run do
    unless label.startsWith (scope ++ "_motion_") && !seen.contains label do return seen
    let some raw := rows[label]? | return seen
    let next := match raw with
      | .calculation (.batch _) => initial
      | .assign .. => saved.map fun m => (Scalar.Motion.rebase? (address vars) {saved} (outline raw) m).getD m
      | _ => saved
    -- A copy is available only along the path from its assignment.
    let copies := if joins.getD label false then [] else copies
    let alive := copies.filter fun m => m.cells.all fun p => !Loans.touched vars raw (address vars p)
    let held := match raw with
      | .calculation (.batch _) => []
      | .calculation (.saved u) => if (word? vars u.dst).isSome then Memo.copy u.key u.dst :: alive else alive
      | _ => alive
    return raw.targets.foldl (fun t k => visit vars rows joins scope initial fuel k next held t) (seen.insert label (saved ++ copies))

private def locations (w : Worker) : Table := Id.run do
  let index : Graph := .ofList w.blocks
  let mut joins : Std.HashMap String Bool := {}
  for (_,b) in w.blocks do
    for label in b.targets do joins := joins.insert label (joins.contains label)
  let mut out : Table := {}
  for (_,b) in w.blocks do
    if let .calculation (.batch first) := b then
      if first.start && first.target.startsWith (first.scope ++ "_motion_") then
        let entries := first.writes.filterMap (Scalar.Motion.Memo.read ·.action)
        out := visit w.vars index joins first.scope entries w.blocks.length first.target entries [] out
  return out

def empty : Plan := { keys := [], need := fun _ => {}, label := id }

def propose (w : Worker) : Plan :=
  if uses w then
    let body := skeleton w
    let p := Scalar.Motion.propose body body
    let sites := locations w
    { p with need := fun label =>
        let prev := p.need label
        match sites[label]? with
        | some rows => {prev with saved := rows ++ prev.saved.filter Memo.direct}
        | none => prev }
  else empty

abbrev ordinary (vars : Vars) (p : Place) := (word? vars p).isSome ∧ ordinal p = none

def Fits (vars : Vars) : Scalar.Object → Prop
  | .outer p => ordinary vars p
  | .temp _ => False

instance : Decidable (Fits vars o) := by cases o <;> unfold Fits <;> infer_instance

abbrev Primary (vars : Vars) (term : Expr) := ∀ o ∈ Scalar.Scoped.references term, Fits vars o

abbrev physical (vars : Vars) (p : Place) := (number? vars p).isSome ∧ ordinal p = none

def produces (vars : Vars) (p : Place) : Block → Prop
  | .assign dst .. => dst = p ∧ ordinary vars p
  | .calculation (.saved u) => u.dst = p ∧ physical vars p
  | _ => False

instance : Decidable (produces vars p b) := by unfold produces; split <;> infer_instance

abbrev Computable (vars : Vars) (n : Need) (p : Place) (e : Expr) :=
  ordinary vars p ∧ p ∈ n.cells ∧ Primary vars e ∧ (Scalar.Motion.Formula.read e).isSome ∧
    Scalar.Motion.sources e ⊆ n.cells

def creates (vars : Vars) (n : Need) (m : Memo) : Block → Prop
  | .assign p e next =>
    Computable vars n p e ∧
      Scalar.Motion.Renews (address vars) (transfer p e next) n m
  | .calculation (.saved u) => physical vars u.dst ∧ (ordinal u.key).isSome ∧ m = Scalar.Motion.Memo.copy u.key u.dst
  | _ => False

instance : Decidable (creates vars n m b) := by unfold creates; split <;> infer_instance

abbrev fixed (vars : Vars) (b : Block) (p : Place) := ¬Loans.touched vars b (address vars p)

abbrev Carries (vars : Vars) (b : Block) (n d : Need) :=
  (∀ p ∈ d.inputs, (p ∈ n.inputs ∧ fixed vars b p) ∨ produces vars p b) ∧
  (∀ m ∈ d.saved, (m ∈ n.saved ∧ ∀ p ∈ m.cells, fixed vars b p) ∨ creates vars n m b)

end Vive.C.Views.Motion
