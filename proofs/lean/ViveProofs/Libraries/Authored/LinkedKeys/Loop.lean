-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.LinkedKeys.Step
import ViveProofs.Libraries.Authored.Rule

/-! The search follows the logical successor rather than the
    physical slot order. It reports membership exactly when
    some visited key has the query’s declared key stream. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Membership
open Reference Reference.Library Collection.Linked IndexedSort
variable (z : Kernel rs ty p q) {a : Arena}
private theorem loop (v : z.cmp.key.Ready x) (ns : List Node) (chain : a.chain l ns 0) (ok : shaped z.cmp.key ns)
    (prior : UInt64) (s : Bank) :
    At p pol q 16 5 m (state a x (Collection.Linked.first ns) prior s)
      (Slices.decision (args a x) m (items z.cmp.key ns x)) := by
  let b := z.cmp.body
  induction ns generalizing l prior s with
  | nil =>
    refine At.eq (b.site 5) 0 rfl ?_ (fun h => (h rfl).elim)
    intro _
    exact miss z (by simp [items]) s
  | cons n ns ih =>
    refine At.eq (b.site 5) n.id rfl (fun h => (chain.1.valid.1 h).elim) ?_
    intro _
    refine rank z chain.1.item (ok n (by simp)) v ?_ s
    intro r answer t
    refine At.eq (b.site 11) r rfl ?_ ?_
    · intro same
      have member : items z.cmp.key (n::ns) x := ⟨n,by simp,answer.tied.mp same⟩
      exact At.rebase (hit (a:=a) (x:=x) (cur:=n.id) (prev:=prior) z member) rfl
    · intro diff
      have apart : ¬z.cmp.key.same n.item x := fun h => diff (answer.tied.mpr h)
      have smaller : items z.cmp.key (n::ns) x=items z.cmp.key ns x := by simp [items,apart]
      rw [smaller]
      exact continue_ z chain.1 (ih chain.2 (fun node h => ok node (by simp [h])) _) t
theorem member (s : Full) (v : z.cmp.key.Ready x) (all : shaped z.cmp.key s.items) :
    Produces p s.policy (Machine.frame q (args s.arena x none)) s.mem
      (Slices.decision (args s.arena x) s.mem (items z.cmp.key s.items x)) := by
  apply begin z
  rw [s.represents.front]
  exact loop z v _ s.represents.chain all 0
structure Request (rs : List Record) (ty : Ty) extends Full where
  value : Value
  plan : StructuralKeys.Plan
  declared : StructuralKeys.Declared rs .structural ty plan
  ready : plan.Ready value
  all : shaped plan items
def spec (r : Request rs ty) : Requirement :=
  let k := r.plan
  ⟨args r.arena r.value none,r.mem,r.policy,Slices.decision (args r.arena r.value) r.mem
    (∃ n∈r.items,k.stream n.item=k.stream r.value)⟩
include z in
theorem completes (r : Request rs ty) : (spec r).run p q := by
  have plan : z.cmp.key=r.plan := z.cmp.witness.declared.unique r.declared
  have h := member z r.toFull (x:=r.value) (by rw [plan]; exact r.ready) (by rw [plan]; exact r.all)
  rw [plan,stream r.all r.ready] at h
  exact h
def rule (rs : List Record) (ty : Ty) := relation "ViveProofs.Libraries.Authored.Membership.spec"
  "A represented linked list and a query whose values admit the structurally declared key traversal"
  "Returns 1 iff a logical list item has the same declared key stream as the query" "Always succeeds"
  "Retains the complete list and query, preserving memory" (@spec rs ty)
  (fun p q => (inspect rs ty p q).map (fun g => ⟨completes g⟩))
def registry (rs : List Record) : Registry | "list_contains",[ty] => some (rule rs ty) | _,_ => none
end Membership

end ViveProofs.Libraries.Authored
