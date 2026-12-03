-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Search
import ViveProofs.Libraries.Preflight
import Vive.Core.Reference.Library.Search.Window.Adapter

namespace ViveProofs.Libraries.Search
open Vive.Core Reference
open Library.Search

def paramKind : Window.Parameter → Kind | .parent => .span | _ => .word

structure WindowCertificate (s : Supplied.Snapshot) (root : String) (q : Query) (params : Window.Order) where
  entry : Entry s root
  parameters : entry.arguments = params.map paramKind
  alternatives : layout entry q
  worker : Window.Certificate entry.graph entry.proc q params

def certifyWindow (s : Supplied.Snapshot) (root : String) (q : Query) (params := Window.order) :
    Result (WindowCertificate s root q params) := do
  let e ← entry s root
  if check : e.arguments = params.map paramKind ∧ layout e q then
    let some w := Window.certify? e.graph e.proc q params | throw s!"'{root}' does not implement windowed {q.name}"
    return ⟨e,check.1,check.2,w⟩
  else throw s!"'{root}' has a different argument or result declaration from windowed {q.name}"

/-- The result of a windowed client uses child-relative indices, even for
    a shifted parent. Only the child has to be sorted. -/
theorem WindowCertificate.search (c : WindowCertificate s root q params) (fit : fits parent)
    (selected : Window.project parent first last = some child) (sorted : Sorted child)
    (key : UInt64) (policy : RunPolicy) (m : Memory) :
    ResultAt c.entry policy c.worker.steps (Window.inputs params q parent first last key) m true
      (Window.outputs params q parent child first last key) m ∧
      ∀ i < last.toNat-first.toNat, parent[first.toNat+i]? = some key ↔ lower child key ≤ i ∧ i < upper child key :=
  ⟨c.entry.resultAt (c.worker.success _ _ fit sorted key _ _ selected policy m),fun _ h => Window.relative selected sorted h⟩

/-- A zero-length window at any legal offset has both insertion points at
    zero. Its parent can contain arbitrary words. -/
theorem WindowCertificate.empty (c : WindowCertificate s root q params) (fit : fits parent)
    (first key : UInt64) (inside : first.toNat ≤ parent.size) (policy : RunPolicy) (m : Memory) :
    ∃ child, Window.project parent first first = some child ∧ lower child key = 0 ∧ upper child key = 0 ∧
      ResultAt c.entry policy c.worker.steps (Window.inputs params q parent first first key) m true
        (Window.outputs params q parent child first first key) m := by
  obtain ⟨child,selected⟩ := Option.isSome_iff_exists.mp ((Window.opens parent first first).mpr ⟨by omega,inside⟩)
  have len := (Window.extent selected).2.2.2
  have sorted : Sorted child := by intro i j ord valid; omega
  obtain ⟨lo,hi⟩ := Window.zero_width selected key
  exact ⟨child,selected,lo,hi,(c.search fit selected sorted key policy m).1⟩

/-- Reversed endpoints and an upper endpoint past the parent length both
    return refusal with all result slots vacant. Every source trace ends
    or stops within the checks, before a call or a read of an element. -/
theorem WindowCertificate.rejected (c : WindowCertificate s root q params) (fit : fits parent)
    (first last key : UInt64) (bad : last.toNat < first.toNat ∨ parent.size < last.toNat)
    (policy : RunPolicy) (m : Memory) :
    let args := Window.inputs params q parent first last key
    ResultAt c.entry policy c.worker.steps args m false args m ∧
      ∀ (σ : Type) (oracle : Provider.Oracle σ) (start final : σ) (trace : List (Surface.Event σ)) after,
        Surface.Traces c.entry.meaning root policy oracle args m start trace after final →
          ∀ ev ∈ trace, checksInput ev.action := by
  have none_ : Window.project parent first last = none := by
    apply Option.not_isSome_iff_eq_none.mp
    rw [Window.opens]
    omega
  obtain ⟨done,safe⟩ := c.worker.refused parent fit key first last none_ policy m
  exact ⟨c.entry.resultAt done,fun _ _ _ _ _ _ path => c.entry.preflight safe path⟩

end ViveProofs.Libraries.Search
