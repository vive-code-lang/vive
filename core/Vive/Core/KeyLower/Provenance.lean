-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Reuse
import Vive.Core.Check.Literals
import Vive.Core.Check.Signatures

/-! Generic specialization replaces procedures. Every nominal layout in the
    resulting graph is an original record, including host borrowing metadata. -/
namespace Vive.Core

open Result

namespace KeyLower

theorem ConcreteImage.build_records (done : ConcreteImage.build p entry all wanted = .ok image) :
    image.program.records = p.records := by
  unfold ConcreteImage.build at done
  obtain ⟨_, _, done⟩ := bind_ok done
  obtain ⟨_, _, done⟩ := bind_ok done
  cases done
  rfl

theorem ConcreteImage.prune_records (image : ConcreteImage)
    (done : image.prune checked entry roots = .ok graph) : graph.records = checked.records :=
  (image.prune_workers done).1

theorem lowerInstances_records (done : lowerInstances p entry all roots = .ok result) :
    result.1.records.Perm p.records := by
  obtain ⟨_,_,_,built,accepted,pruned⟩ := lowerInstances_build done
  have perm := ConcreteImage.recheck_records accepted
  rw [ConcreteImage.build_records built] at perm
  rw [pruned.1]
  exact perm

theorem Rescoped.literals (scope : Rescoped a b) (known : ByteLiterals.Declared data a) : ByteLiterals.Declared data b := by
  induction scope with
  | same => exact known
  | hide _ ih => exact ih

theorem Pruned.interned (scope : Pruned p q) (known : ByteLiterals.Interned p) : ByteLiterals.Interned q := by
  intro b hit
  obtain ⟨a, member, kept⟩ := scope.worker hit
  rw [scope.2.1]
  exact kept.literals (known a member)

end KeyLower

/-- The reference runner specializes a single root. Its declaration
order can change, preserving the full layout and nominal name of each record. -/
theorem lowerKeys_records (done : lowerKeys p name keep = .ok graph) : graph.records.Perm p.records := by
  unfold lowerKeys at done
  obtain ⟨_, _, done⟩ := bind_ok done
  split at done <;> obtain ⟨_, made, eq⟩ := bind_ok done <;> cases eq
  · obtain ⟨maybe,reused,done⟩ := bind_ok made
    cases maybe with
    | some g =>
      cases done
      rw [(KeyLower.sourceGraphWith_results reused).1]
    | none => exact KeyLower.lowerInstances_records done
  exact KeyLower.lowerInstances_records made

/-- Every emitted literal descriptor indexes its complete original data. -/
theorem lowerKeys_interned (done : lowerKeys p name = .ok graph) : ByteLiterals.Interned graph := by
  obtain ⟨_, _, _, _, _, checked, scope⟩ := KeyLower.lowerKeys_build done
  exact scope.interned (KeyLower.ConcreteImage.recheck_interned checked)

theorem KeyLower.Pruned.method_parameter {image : KeyLower.ConcreteImage}
    (scope : KeyLower.Pruned raw graph) (checked : image.recheck = .ok raw)
    (member : q ∈ graph.procs) (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) :
    q.decl.params.isEmpty = false := by
  obtain ⟨a, hit, worker⟩ := scope.worker member
  obtain ⟨params, same, native⟩ := worker.signature
  rw [params]
  exact KeyLower.ConcreteImage.recheck_method_parameter checked hit (native ▸ leaf) (same ▸ method)

theorem lowerKeys_method_parameter (done : lowerKeys p name = .ok graph) (member : q ∈ graph.procs)
    (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) : q.decl.params.isEmpty = false := by
  obtain ⟨_, _, _, _, _, checked, scope⟩ := KeyLower.lowerKeys_build done
  exact scope.method_parameter checked member leaf method

/-- A selector assigning fresh worker names uses the same forced
    specialization as the public reference host runner. -/
theorem Checked.reachableNamed_forced (made : Checked.reachableNamed p name = .ok (graph, names))
    (fresh : names ≠ []) : lowerKeys p name = .ok graph := by
  obtain ⟨all, found, done⟩ := bind_ok made
  obtain ⟨maybe, _, done⟩ := bind_ok done
  cases maybe with
  | some _ => cases done; contradiction
  | none =>
    change KeyLower.lowerInstances p name all = .ok (graph,names) at done
    simp [lowerKeys, KeyLower.concreteInstances, found, done, bind, Except.bind, pure, Except.pure]

theorem Checked.reachableNamed_records (made : Checked.reachableNamed p name = .ok (graph, names)) :
    graph.records.Perm p.records := by
  obtain ⟨_,_, reuse | ⟨_,_,_,built,checked,scope⟩⟩ := KeyLower.reachableNamed_origin made
  · rw [(KeyLower.sourceGraph_workers reuse).1]
  · rw [scope.1, ← KeyLower.ConcreteImage.build_records built]
    exact KeyLower.ConcreteImage.recheck_records checked

theorem Checked.reachableNamed_interned (original : ByteLiterals.Interned p)
    (made : Checked.reachableNamed p name = .ok (graph, names)) : ByteLiterals.Interned graph := by
  obtain ⟨_, _, reuse | ⟨_, _, _, _, checked, scope⟩⟩ := KeyLower.reachableNamed_origin made
  · obtain ⟨_, data, bodies⟩ := KeyLower.sourceGraph_workers reuse
    intro q hit
    rw [data]
    exact original _ (bodies _ hit).1
  · exact scope.interned (KeyLower.ConcreteImage.recheck_interned checked)

end Vive.Core
