-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Reads
import Vive.Core.Reference.Interleaving.ByteSteps

/-! Disposing of a borrowed descriptor leaves the shared store intact.
    A buffer of such values returns its retained capacity. Two concurrent
    returns of capacity commute, including when a worker retains its
    buffer on the other exit. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open Confluence (Thread Job job)
open FrameOccupancy.Composition (Layout Shaped layout)

private def inert : Layout → Bool
  | .word | .octet | .fp _ | .bytes | .text | .span | .reference _ | .slice _ => true
  | _ => false

private def accounted (rs : List Record) : Layout → Bool
  | .buffer t => inert (layout rs t)
  | t => inert t

private theorem unused (shape : Shaped records ty value) (kind : inert ty) : release value m = m := by
  cases shape <;> first | contradiction | rw [release.eq_def]

private theorem discarded (xs : List Value) (simple : ∀ v ∈ xs, ∀ m, release v m = m) : xs.foldr release m = m := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldr_cons,simple a List.mem_cons_self]
    exact ih (fun v h => simple v (List.mem_cons_of_mem _ h))

private def returnCapacity (n : Nat) (m : Memory) := {m with held := m.held - n}

private theorem total (shape : Shaped records ty value) (kind : accounted records ty) :
    ∃ n, ∀ m, release value m = returnCapacity n m := by
  by_cases simple : inert ty
  · exact ⟨0,fun m => unused shape simple⟩
  · cases shape <;> try contradiction
    rename_i xs t cap stored
    refine ⟨cap,fun m => ?_⟩
    rw [release.eq_def]
    change xs.foldr release _ = _
    rw [←Array.foldr_toList]
    exact discarded xs.toList (fun v h _ => unused (stored v (Array.mem_toList_iff.mp h)) kind)

private def returned (rs : List Record) (d : Proc) : Instr → Bool
  | .step (.drop i) .. => accounted rs (layout rs (Check.slotAt d i).ty)
  | _ => false

def releaseOnly (rs : List Record) (d : Proc) (ins : Instr) := frameOnly ins || returned rs d ins

private theorem either (ok : accepts a (releaseOnly rs)) :
    accepts a (fun _ => frameOnly) ∨ accepts a (returned rs) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp [accepts,pc,releaseOnly] at ok ⊢
  exact ok

theorem typed (visit : Hosted.Visits src p names policy q args t) :
    ∀ a ∈ leaves (job t), Hosted.Stored p a.frame.proc a.frame.slots := by
  induction visit with
  | active live =>
    intro x hx
    cases List.mem_singleton.mp hx
    obtain ⟨_,_,_,_,_,cells⟩ := live.site.typed
    exact fun _ _ h => cells.typedSlot h
  | done => simp [job,leaves]
  | joining _ _ _ _ _ _ il ir => exact fun x hx => (List.mem_append.mp hx).elim (il x) (ir x)

private theorem effect {a : Thread} (ret : accepts a (returned p.records)) (typed : Hosted.Stored p a.frame.proc a.frame.slots)
    (ran : advance p cfg policy a m = .ok (u,z)) :
    ∃ n, z = returnCapacity n m ∧ ∀ other, advance p cfg policy a other = .ok (u,returnCapacity n other) := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,pc,Option.any] at ret
  · contradiction
  unfold returned at ret
  split at ret
  case h_2 => contradiction
  rename_i i yes no
  simp only [advance,pc] at ran
  cases val : liveAt a.frame.slots i <;>
    simp [Machine.advance,pc,runOp,val,bind,Except.bind,pure,Except.pure,Except.map] at ran
  obtain ⟨n,fee⟩ := total (typed _ _ (FrameOccupancy.Composition.source_slot val)) ret
  obtain ⟨rfl,rfl⟩ := ran
  refine ⟨n,fee m,fun other => ?_⟩
  simp [advance,Machine.advance,pc,runOp,val,fee,bind,Except.bind,pure,Except.pure,Except.map,Confluence.memory,Confluence.body]

private theorem swap (i j : Nat) (m : Memory) :
    returnCapacity i (returnCapacity j m) = returnCapacity j (returnCapacity i m) := by
  unfold returnCapacity
  dsimp only
  rw [show m.held-j-i = m.held-i-j by omega]

theorem Commute.releases {p : Checked} (left : accepts a (releaseOnly p.records)) (right : accepts b (releaseOnly p.records))
    (l : Hosted.Stored p a.frame.proc a.frame.slots) (r : Hosted.Stored p b.frame.proc b.frame.slots) :
    Commute (advance p cfg policy) a b m := by
  rcases either left with pure_ | dropL
  · exact Commute.only pure_
  rcases either right with pure_ | dropR
  · exact Commute.symm (Commute.only pure_)
  intro _ _ _ _ lrun rrun
  obtain ⟨i,rfl,li⟩ := effect dropL l lrun
  obtain ⟨j,rfl,rj⟩ := effect dropR r rrun
  exact ⟨_,rj _,by rw [li,swap]⟩

end ViveProofs.Concurrency.Interference
