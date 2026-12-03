-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Select.Contract
import ViveProofs.Libraries.Resident.Sort.Contract
import ViveProofs.Libraries.IndexedSort.Workers.Direction

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Directional

/-- A policy may reverse the declared order by selecting the arguments
    of the ordinary structural comparison. -/
def ordering (flag : UInt64) (o : Order Value) := if flag = 0 then o else o.flip

def code (idx : Nat) (refs : String) : List Instr :=
  [.step (.borrow 4 0 ⟨true,[idx]⟩) 1 1,
   .step (.scalar 5 (.project 4 ⟨true,[]⟩)) 2 2,
   .step (.drop 4) 3 3,
   .step (.cmp .eq (.reg 5) (.lit 0)) 4 6,
   .step (.call refs [] [1, 2, 3] []) 5 5,
   .ret true,
   .step (.call refs [] [2, 1, 3] []) 7 7,
   .ret true]

structure OrderReader (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  idx : Nat
  refs : Target p
  key : Target p
  witness : StructuralKeys.Witness rs p key.proc .compareRef ty
  compare : Body refs.proc (Natural.keysCode key.name) 1
  body : Body q (code idx refs.name) 2

def inspect (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (OrderReader rs p q ty) := do
  let some (.step (.borrow _ _ ⟨true,[idx]⟩) _ _) := (q.code[0]? : Option Instr) | none
  let refs ← target p q 4
  let key ← target p refs.proc 1
  let witness ← (StructuralKeys.inspect rs p key.proc .compareRef ty).toOption
  let compare ← body? refs.proc (Natural.keysCode key.name) 1
  let body ← body? q (code idx refs.name) 2
  return ⟨idx,refs,key,witness,compare.down,body.down⟩

private theorem call (g : OrderReader rs p q ty) (x y : Value) (present : Keys.Present policy g.idx)
    (chosen : Keys.Field policy g.idx = .word flag)
    (arranged : if flag = 0 then a = x ∧ b = y else a = y ∧ b = x)
    (ran : Returns p pol count (Machine.frame g.refs.proc (comparison a b none)) m true (comparison a b (some r)) m) :
    ∃ n, Returns p pol n (Machine.frame q (callback policy x y none)) m true (callback policy x y (some r)) m := by
  let s := ((Bank.empty.set 0 (ref policy)).set 1 (ref x)).set 2 (ref y)
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (s := s) (n := 6) ?_ rfl
  refine Keys.take (g.body.site 0) present rfl ?_
  rw [chosen]
  refine At.write (g.body.site 1) 5 flag rfl ?_
  refine dropRef (g.body.site 2) (.word flag) rfl ?_
  refine At.zero (g.body.site 3) flag rfl ?_ ?_
  · intro zero
    rw [if_pos zero] at arranged
    rw [arranged.1,arranged.2] at ran
    refine At.call g.refs (g.body.site 4) (·.set 3 (tag (some r))) ran rfl (by exact Nat.le_refl 3)
      (restore_set (by simp) rfl) ?_
    exact At.finish (g.body.site 5) (callback policy x y (some r)) rfl ⟨rfl,rfl,rfl⟩
  · intro reverse
    rw [if_neg reverse] at arranged
    rw [arranged.1,arranged.2] at ran
    refine At.call g.refs (g.body.site 6) (·.set 3 (tag (some r))) ran rfl (by exact Nat.le_refl 3)
      (restore_set (by simp) rfl) ?_
    exact At.finish (g.body.site 7) (callback policy x y (some r)) rfl ⟨rfl,rfl,rfl⟩

theorem OrderReader.policy (g : OrderReader rs p q ty) {w : Window} (field : Keys.Present w.policy g.idx)
    (direction : Keys.Field w.policy g.idx = .word flag)
    (domain : w.allowed = g.witness.plan.Ready) (order : w.order = ordering flag g.witness.plan.order) :
    Callable p q w fallible := by
  intro pol m x y ok yes
  change w.allowed x at ok
  change w.allowed y at yes
  rw [domain] at ok yes
  by_cases forward : flag = 0
  · obtain ⟨_,r,ran,rank⟩ := g.witness.meaning pol m x y ok yes
    obtain ⟨_,result_⟩ := Natural.keys g.key g.compare ran
    obtain ⟨n,issued⟩ := call g x y field direction (by simp [forward]) result_
    refine ⟨n,some r,issued,?_⟩
    change Three w.order _ _ _
    rw [order,ordering,if_pos forward]
    exact rank.three
  · obtain ⟨_,r,ran,rank⟩ := g.witness.meaning pol m y x yes ok
    obtain ⟨_,result_⟩ := Natural.keys g.key g.compare ran
    obtain ⟨n,issued⟩ := call g x y field direction (by simp [forward]) result_
    refine ⟨n,some r,issued,?_⟩
    change Three w.order _ _ _
    rw [order,ordering,if_neg forward]
    exact ⟨rank.values,rank.left.mp,rank.right.mp⟩

end Directional

abbrev Engine.matcher (e : Engine p) := e.child.view_.cmp.proc

def Select.PolicyWorker.directional? (g : Select.PolicyWorker p q) (rs : List Record) :=
  Directional.inspect rs p g.implementation.range.engine.matcher g.ty

def Unstable.PolicyWorker.directional? (g : Unstable.PolicyWorker p q) (rs : List Record) :=
  Directional.inspect rs p g.implementation.engine.matcher g.ty

namespace Directional

def window (plan : StructuralKeys.Plan) (policy : Value) (flag : UInt64) (xs : Storage) (cap : Nat) (first count : UInt64)
    (inside : first.toNat+count.toNat ≤ xs.size) (sized : first.toNat+count.toNat ≤ UInt64.size) : Window :=
  { Natural.window plan xs cap first count inside sized with policy, order := ordering flag plan.order }

/-- The runtime flag chooses the key orientation. Inspecting the
    implementation discharges the general comparator premise. -/
theorem select (g : Select.PolicyWorker p q) (d : OrderReader rs p g.implementation.range.engine.matcher g.ty)
    (policy : Value) (flag : UInt64) (field : Keys.Present policy d.idx) (direction : Keys.Field policy d.idx = .word flag)
    (xs : Storage) (cap : Nat) (first count rank : UInt64)
    (inside : first.toNat+count.toNat ≤ xs.size) (sized : first.toNat+count.toNat ≤ UInt64.size)
    (valid : ∀ i, i < count.toNat → d.witness.plan.Ready (contents xs (i+first.toNat))) :
    let w := window d.witness.plan policy flag xs cap first count inside sized
    ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (Select.args w xs rank.toNat)) m ok (Select.args w ys rank.toNat) m ∧
      Select.Positioned (ordering flag d.witness.plan.order) xs ys first.toNat count.toNat rank.toNat ok := by
  let w := window d.witness.plan policy flag xs cap first count inside sized
  have accepts : g.implementation.range.engine.Accepts w := d.policy field direction rfl rfl
  obtain ⟨fuel,ok,ys,ran,post⟩ := Select.byOrder g.implementation accepts (w.valid valid) rank.toNat_lt
  exact ⟨fuel,ok,ys,ran,post.returns_iff id,post.valid.size,post.whole,post.outside,post.selection.ranked⟩

theorem sort (g : Unstable.PolicyWorker p q) (d : OrderReader rs p g.implementation.engine.matcher g.ty)
    (policy : Value) (flag : UInt64) (field : Keys.Present policy d.idx) (direction : Keys.Field policy d.idx = .word flag)
    (xs : Storage) (cap : Nat) (first count : UInt64)
    (inside : first.toNat+count.toNat ≤ xs.size) (sized : first.toNat+count.toNat ≤ UInt64.size)
    (valid : ∀ i, i < count.toNat → d.witness.plan.Ready (contents xs (i+first.toNat))) :
    let w := window d.witness.plan policy flag xs cap first count inside sized
    ∃ fuel ys, Returns p pol fuel (Machine.frame q (w.childArgs xs)) m true (w.childArgs ys) m ∧
      ys.size = xs.size ∧ Edits first.toNat (first.toNat+count.toNat) (contents xs) (contents ys) ∧
      Sorted (ordering flag d.witness.plan.order) (shift (contents ys) first.toNat) count.toNat := by
  let w := window d.witness.plan policy flag xs cap first count inside sized
  have accepts : g.implementation.engine.Accepts w := d.policy field direction rfl rfl
  obtain ⟨fuel,ok,ys,ran,live,may,result⟩ := Unstable.byOrder (pol := pol) (m := m) g.implementation accepts (w.valid valid)
  cases ok with
  | false => exact False.elim (may rfl)
  | true => exact ⟨fuel,ys,ran,live.size,Window.whole live result.edits.moves,(result.sorted rfl).all⟩

end Directional

end ViveProofs.Libraries.Resident
