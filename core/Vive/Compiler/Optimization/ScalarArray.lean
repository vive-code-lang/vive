-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.ScalarArray.Edits
import Vive.Compiler.Optimization.Borrows

/-! Follow the correspondence between inline array cells and private
    scalar slots through the selected graph. A join keeps only bindings
    valid on every incoming edge. Check the proposal one label at a time. -/

namespace Vive.Compiler.Optimization.ScalarArray
open Core Reference

private def edit? (r : Row) (i j : Instr) : Option (Edit r i j) :=
  match i,j with
  | .step (.object (.fill d src count)) y n, .jump to_ =>
    if h : to_ = y then some (h.symm ▸ fill r d src count y n) else none
  | .step (.clear d) y n, .jump to_ =>
    if h : to_ = y then some (h.symm ▸ clear r d y n) else none
  | .step (.drop d) y n, .jump to_ =>
    if h : to_ = y then some (h.symm ▸ drop r d y n) else none
  | .step (.borrowCell ref root (.lit k)) y n, .jump to_ =>
    match hit : home? r.bindings root (some k.toNat) with
    | some d => if h : to_ = y then some (h.symm ▸ borrow r ref root k d y n hit) else none
    | none => none
  | .step (.scalar d (.project ref ⟨true,[]⟩)) y n, .jump to_ =>
    if h : to_ = y ∧ home? r.bindings ref none = some d then
      some (h.1.symm ▸ project r d ref y n h.2)
    else none
  | .step (.exchange root (.lit k) item) y n, .step (.scalar home (.copy src)) yes no =>
    if h : src = item ∧ yes = y ∧ no = y then
      some (by rw [h.1,h.2.1,h.2.2]; exact exchange r root k item home y n false)
    else none
  | .step (.exchange root (.lit k) item) y n, .step (.set home (.reg src)) yes no =>
    if h : src = item ∧ yes = y ∧ no = y then
      some (by rw [h.1,h.2.1,h.2.2]; exact exchange r root k item home y n true)
    else none
  | _,_ => none

private def join (x y : Row) :=
  Row.mk (x.hidden ++ y.hidden.filter (!x.hidden.contains ·)) (x.bindings.filter y.bindings.contains)

structure Table where
  row : Nat → Row
  entry : (row 0).bindings = []

def Table.positions (t : Table) : Positions := fun pc => (t.row pc).hidden

def Table.relation (t : Table) : Relation := fun pc => (t.row pc).holds

theorem Table.initial (t : Table) (s : Slots) : t.relation 0 s s := ⟨rfl,by simp [Held,t.entry]⟩

def infer (a b : CheckedProc) (ordinaryEdges : Nat → Hidden → List (Nat × Hidden)) : Option Table := do
  let rows ← Analysis.forward b.code.size (Row.mk [] []) join fun pc r =>
    let i := a.code[pc]?.getD .fault
    let j := b.code[pc]!
    match edit? r i j with
    | some e => [(e.dest,e.after)]
    | none =>
      let kept := retained r.bindings i j
      (ordinaryEdges pc r.hidden).map fun (k,h) => (k,⟨h,kept⟩)
  let row := fun pc : Nat => rows[pc]?.join.getD ⟨[],[]⟩
  if initial : (row 0).bindings = [] then some ⟨row,initial⟩ else none

private theorem Held.restrict (held : Held bs s t) (sub : wanted.all bs.contains) : Held wanted s t := by
  intro b h
  exact held b (List.contains_iff_mem.mp (List.all_eq_true.mp sub b h))

private theorem arrives (ran : perform j policy t mem = .ok out) : out.pc ∈ j.successors := by
  cases j with
  | ret _ | fault => cases ran
  | jump _ => cases ran; simp [Instr.successors,Instr.edges]
  | step op y n =>
    dsimp only [perform] at ran
    cases raw : runOp policy t mem op <;> rw [raw] at ran
    · contradiction
    · cases ran; exact runOp_successor raw

def check (table : Table) (pc : Nat) (facts : Point) (i j : Instr) :
    Option (PLift (Action (table.relation pc) table.relation facts i j)) := do
  let r := table.row pc
  if let some e := edit? r i j then
    let dst := table.row e.dest
    if ok : e.ready facts ∧ e.after.hidden.covered dst.hidden ∧ dst.bindings.all e.after.bindings.contains then
      return ⟨e.left,e.right,fun known pair => by
        obtain ⟨_,_,left,right,same,held⟩ := e.runs ok.1 known pair
        rw [left,right]
        exact .done ⟨same.widen ok.2.1,held.restrict ok.2.2⟩⟩
  let step ← checkPlaces r.hidden table.positions facts i j
  let kept := retained r.bindings i j
  if ok : ∀ k ∈ j.successors, (table.row k).bindings.all kept.contains then
    return ⟨step.down.left,step.down.right,by
      intro s t mem policy known pair
      have both := step.down.step (mem := mem) (policy := policy) known pair.1
      generalize left : perform i policy s mem = x at both ⊢
      generalize right : perform j policy t mem = y at both ⊢
      cases both with
      | error => exact .error
      | done same => exact .done ⟨same,(pair.2.retained left right).restrict (ok _ (arrives right))⟩⟩
  none

end Vive.Compiler.Optimization.ScalarArray
