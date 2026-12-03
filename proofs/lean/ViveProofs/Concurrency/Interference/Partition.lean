-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Arms
import ViveProofs.Concurrency.Interference.Isolation

/-! A parent can read its windows after the workers join. The effect
    check restricts which operations can occur together, and the
    isolation proof supplies disjoint lanes for simultaneous writes. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open Confluence (Thread thread job)

def bounded (i : Instr) := Confluence.instruction i || readOnly i

theorem bounded.supported (ok : bounded i) : allowed d i :=
  (Bool.or_eq_true_iff.mp ok).elim Interference.supported readOnly.supported

private theorem which (ok : accepts a (fun _ => bounded)) : a.eligible ∨ accepts a (fun _ => readOnly) := by
  cases h : a.frame.proc.code[a.frame.pc]? <;> simp [Thread.eligible,accepts,h,bounded] at ok ⊢
  exact ok

private theorem size {a : Thread} (ok : accepts a (fun _ => bounded)) (ran : advance p cfg policy a m = .ok (u,z)) :
    z.regions.size = m.regions.size := by
  rcases which ok with fields | reader
  · rw [vary fields ran]
    cases a.write <;> simp [Confluence.apply]
  · rw [same reader ran]

private theorem extent (eff : Confluence.Effects p cfg policy w xs z) (ok : ∀ a ∈ xs, accepts a (fun _ => bounded)) :
    z.memory.regions.size = w.memory.regions.size := by
  induction eff with
  | nil => rfl
  | next ran _ ih =>
    have fit := ok _ List.mem_cons_self
    have used := active (Confluence.accepts.mono fit (fun _ _ => bounded.supported)) ran
    exact (ih (fun x h => ok x (List.mem_cons_of_mem _ h))).trans (size fit used)

theorem partitioned {scope : Hosted.Certificate src p name} (profile : inventory p (fun _ => bounded)) (whole : gates p true)
    (grants : Hosted.permissions p scope.frame.names) (plan : Hosted.Partitions p scope.frame.names)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (apart : Hosted.ExclusiveArgs p.records scope.proc args) (occupied : Occupied m)
    (ready : Runnable.Progress p cfg policy scope.proc args m Hosted.closed () (fun _ _ => true)) :
    Connection (Source.entry p cfg policy scope.proc args m) := by
  refine ⟨ready,?_⟩
  rintro _ ⟨t,w,ts,ran,rfl⟩
  have live := visits (scope := scope) typed ran
  obtain ⟨clean,actives⟩ := known live
  refine ⟨clean,fun a h => Confluence.accepts.mono ((actives a h).accepts profile) (fun _ _ => bounded.supported),?_⟩
  have all := Confluence.inventory.history (scope := scope) (m := m) (cfg := cfg) (policy := policy) (ticks := ts) profile typed
  have good := List.all_eq_true.mp all
  have eq : w.memory.regions.size = m.regions.size := extent (Confluence.project good ran).2 good
  have tree := Hosted.stockSeparated (c := scope) typed grants plan apart ran
  apply gates.independent whole live
  exact fun _ => compatible occupied eq tree (fun a h => Hosted.has_rights grants (actives a h).1)

end ViveProofs.Concurrency.Interference
