-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Residency.Replay
import ViveProofs.Concurrency.Interference.Sites
import ViveProofs.Concurrency.Interference.Writes
import ViveProofs.Concurrency.Confluence.Graph
import Vive.Core.Reference.Interleaving.Separation

/-! Turn simultaneous write operands into the physical byte permissions
    of the compiler-checked worker partition. Each turn can touch a
    different number of lanes, or repeat an earlier write. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open Confluence (Thread thread job)

private theorem descriptor (read : readByteView slots i = .ok v) : slots[i]! = some (.byteView v) := by
  obtain ⟨x,slot,typed⟩ := Result.bind_ok read
  cases x <;> cases typed
  exact FrameOccupancy.Composition.source_slot slot

private theorem recorded (ok : Confluence.record slots op = some f) :
    ∃ dst pos val, op = .byteStore dst pos val f.layout ∧ readByteView slots dst = .ok f.view ∧
      f.index + f.layout.bytes ≤ f.view.length := by
  cases op <;> try contradiction
  rename_i dst pos value layout
  simp only [Confluence.record] at ok
  cases view : readByteView slots dst <;> simp only [view,Except.toOption,bind,Option.bind] at ok
  · contradiction
  cases idx : readArg slots pos <;> simp only [idx] at ok
  · contradiction
  cases val : readArg slots value <;> simp only [val] at ok
  · contradiction
  split at ok
  · contradiction
  · rename_i fits
    cases ok
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at fits
    exact ⟨_,_,_,rfl,view,Nat.le_of_not_gt fits.1.1⟩

theorem offers {a : Thread} (rights : Hosted.rights p a.frame.proc) (write : a.write = some f) (lane : Fin f.layout.bytes) :
    Hosted.offers p.records a.frame.proc a.frame.slots f.view.region (f.start+lane.val) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [Thread.write,pc,bind,Option.bind] at write
  · contradiction
  rename_i ins
  cases ins <;> try contradiction
  obtain ⟨dst,pos,val,rfl,src,room⟩ := recorded write
  have permit := (Hosted.allowed rights pc).1
  simp only [Hosted.grants,Bool.and_eq_true,beq_iff_eq] at permit
  refine ⟨dst,_,permit.1,descriptor src,?_⟩
  simp only [permit.2,Interleaving.Objects.scale,covers,Nat.mul_one,true_and,Confluence.Field.start]
  omega

private theorem fit_index {q : CheckedProc} {i : Nat} (h : Schedule.descriptor q i) : i < q.decl.args.length := by
  by_cases ok : i < q.decl.args.length
  · exact ok
  · have abs : q.decl.args[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt ok)
    simp [Schedule.descriptor,abs] at h

/-- A single editable input needs no address-separation premise
    when each other supplied formal is a value. -/
def isolatedInput (q : CheckedProc) := decide (∀ i j : Fin q.decl.args.length, Hosted.Incompatible q i.val q j.val → i = j)

theorem isolatedArgs (ok : isolatedInput q) : Hosted.ExclusiveArgs rs q slots := by
  intro i j ne inc _ _ _ _ _ _
  obtain ⟨pair_,r⟩ := Bool.and_eq_true_iff.mp inc
  obtain ⟨l,_⟩ := Bool.and_eq_true_iff.mp pair_
  have key := of_decide_eq_true ok ⟨i,fit_index l⟩ ⟨j,fit_index r⟩ inc
  exact ((ne.resolve_left Bool.false_ne_true) (congrArg Fin.val key)).elim

theorem compatible {p : Checked} {m original : Memory}
    (size : m.regions.size = original.regions.size)
    (tree : Hosted.Workers p (Residency.fill original) (Hosted.Isolated p.records) t)
    (right : ∀ a ∈ leaves (job t), Hosted.rights p a.frame.proc) : Pairs (Compatible m) t := by
  intro xs ys a b one two ne x y hx hy loc reg i j same
  have A := offers (right _ (present one)) hx i
  have B := offers (right _ (present two)) hy j
  rw [←reg,←same] at B
  have memory := Residency.present (m := original) (ByteRegion.valid_of_size size loc)
  exact (ne (tree.exclusive memory one two A B)).elim

private theorem count (xs : List Confluence.Field) (m : Memory) :
    (Confluence.perform xs m).regions.size = m.regions.size := by
  induction xs generalizing m with
  | nil => rfl
  | cons f fs ih => exact (ih (f.apply m)).trans (f.size m)

/-- Prove the diamond at every reached state using static partition
    checks and entry separation. Ordered writes by the same worker
    can overwrite a previous value at the same physical address. -/
theorem writing {scope : Hosted.Certificate src p name} (profile : Confluence.covers p)
    (grants : Hosted.permissions p scope.frame.names) (plan : Hosted.Partitions p scope.frame.names)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (apart : Hosted.ExclusiveArgs p.records scope.proc args)
    (ready : Runnable.Progress p cfg policy scope.proc args m Hosted.closed () (fun _ _ => true)) :
    Connection (Source.entry p cfg policy scope.proc args m) := by
  refine ⟨ready,?_⟩
  rintro _ ⟨t,w,ts,ran,rfl⟩
  obtain ⟨clean,active⟩ := known (visits (scope := scope) typed ran)
  have ok (a : Thread) (mem : a ∈ leaves (job t)) : a.eligible :=
    (active a mem).accepts (mode := fun _ => Confluence.instruction) profile
  refine ⟨clean,?_,?_⟩
  · exact fun a h => Confluence.accepts.mono (mode := fun _ => Confluence.instruction) (ok a h) (fun _ _ => supported)
  · have all := Confluence.covers.eligible (scope := scope) (m := m) (cfg := cfg) (policy := policy) (ticks := ts) profile typed
    have good := List.all_eq_true.mp all
    have eq := (Confluence.project good ran).2.performs good
    have size : w.memory.regions.size = m.regions.size := by rw [eq,count]; rfl
    have again := Residency.run (fun _ mem => Confluence.accepts.mono (mode := fun _ => Confluence.instruction)
      (good _ mem) (fun _ _ fit => Bool.or_eq_true_iff.mpr (.inl fit))) ran
    have tree := Hosted.stockSeparated (c := scope) typed grants plan apart again
    have isolation : Pairs (Compatible w.memory) t := compatible size tree (fun a h => Hosted.has_rights grants (active a h).1)
    apply pairs
    exact fun one two ne => Commute.stores (ok _ (present one)) (ok _ (present two)) (isolation one two ne)

end ViveProofs.Concurrency.Interference
