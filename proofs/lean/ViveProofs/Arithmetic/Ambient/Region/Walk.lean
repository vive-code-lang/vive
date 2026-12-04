-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Step
import Vive.Core.Reference.Provider.Caller

/-!
# Composing ordinary steps in the actual provider machine

A verified straight-line path has a single resulting slot array.
Its input and output positions admit the same completed executions,
with the same return frames, allocations and host states.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
open Provider (Execution)
variable {d : Plan} {ctx : Point d} {s : Slots} {facts : Facts} {q : CheckedProc}

structure State (ctx : Point d) (q : CheckedProc) (s : Slots) (facts : Facts) : Prop where
  size : s.size = q.decl.slots.length
  known : Holds ctx s facts

abbrev At (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (q : CheckedProc) (pc : Nat) (s : Slots) (m : Memory) :=
  Execution p policy oracle ⟨q,pc,s⟩ [] m

def Same (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (q : CheckedProc) (m : Memory)
    (start : Nat) (s : Slots) (finish : Nat) (t : Slots) :=
  ∀ host result final last, At p policy oracle q start s m host result final last ↔ At p policy oracle q finish t m host result final last

private theorem jump (hit : q.code[pc]? = some (.jump next_)) :
    Machine.advance p policy ⟨q,pc,s⟩ [] mem = .ok (.next ⟨q,next_,s⟩ [] mem) := by
  simp [Machine.advance,hit,pure,Except.pure]

private theorem step {r : Rule} (hit : q.code[pc]? = some (.step (r.op d) yes no))
    (area : r.accesses → mem = ctx.x.mem) (ok : r.ready ctx) (read : Holds ctx s (r.needs d)) :
    Machine.advance p policy ⟨q,pc,s⟩ [] mem =
      .ok (.next ⟨q,yes,s.set! (r.write d).1 ((r.write d).2.eval ctx)⟩ [] mem) := by
  have h := instruction (policy := policy) r _ area ok read
  cases r <;> simp only [Rule.op] at h hit <;> simp [Machine.advance,hit,h,bind,Except.bind,pure,Except.pure]

private theorem changed (h : product op ≠ op) :
    ∃ dst k i, op = .bin .mul dst (.lit k) (.reg i) := by
  unfold product at h
  split at h
  · exact ⟨_,_,_,rfl⟩
  · contradiction

private theorem commuted (dst i : Nat) (k : UInt64) :
    runOp policy s m (.bin .mul dst (.reg i) (.lit k)) = runOp policy s m (.bin .mul dst (.lit k) (.reg i)) := by
  have lit : readArg s (.lit k) = .ok k := rfl
  cases h : readArg s (.reg i) <;>
    simp [runOp,lit,h,bind,Except.bind,pure,Except.pure,IR.Bin.eval,UInt64.mul_comm]

private theorem operation {r : Rule} (hit : q.code[pc]? = some (.step raw yes no)) (form : product raw = r.op d)
    (area : r.accesses → mem = ctx.x.mem) (ok : r.ready ctx) (read : Holds ctx s (r.needs d)) :
    Machine.advance p policy ⟨q,pc,s⟩ [] mem =
      .ok (.next ⟨q,yes,s.set! (r.write d).1 ((r.write d).2.eval ctx)⟩ [] mem) := by
  by_cases original : product raw = raw
  · rw [original] at form
    exact step (form ▸ hit) area ok read
  obtain ⟨dst,k,i,rfl⟩ := changed original
  have h := instruction (policy := policy) r _ area ok read
  rw [←form,product,commuted] at h
  simp [Machine.advance,hit,h,bind,Except.bind,pure,Except.pure]

def Safe (ctx : Point d) (rs : List Rule) := ∀ r ∈ rs, r.ready ctx

def Synchronized (ctx : Point d) (m : Memory) (rs : List Rule) := ∀ r ∈ rs, r.accesses → m = ctx.x.mem

theorem walkWith (area : Synchronized ctx m rs) (proof : Walk d q pc facts rs finish target)
    (ok : Safe ctx rs) (from_ : State ctx q s facts) :
    ∃ t, State ctx q t target ∧ Same p policy oracle q m pc s finish t := by
  induction proof generalizing s with
  | done h => exact ⟨s,⟨from_.size,keep from_.known h⟩,fun _ _ _ _ => Iff.rfl⟩
  | keep _ _ ih => exact ih (fun x hx => area x (.tail _ hx)) (fun x hx => ok x (.tail _ hx)) from_
  | jump hit _ ih =>
    obtain ⟨t,passed,eq⟩ := ih area ok from_
    exact ⟨t,passed,fun a b c e => (Execution.after (jump hit)).trans (eq a b c e)⟩
  | alias pure_ always hit chosen place _ ih =>
    have read := keep from_.known chosen
    rw [← from_.size] at place
    obtain ⟨t,passed,eq⟩ := ih area ok ⟨by simpa using from_.size,put from_.known place⟩
    exact ⟨t,passed,fun a b c e => (Execution.after (step hit (fun bad => by rw [pure_] at bad; contradiction) (always ctx) read)).trans (eq a b c e)⟩
  | step hit form chosen place _ ih =>
    have read := keep from_.known chosen
    have ok_ := ok _ (.head _)
    rw [← from_.size] at place
    obtain ⟨t,passed,eq⟩ := ih (fun r hr => area r (.tail _ hr)) (fun r hr => ok r (.tail _ hr)) ⟨by simpa using from_.size,put from_.known place⟩
    exact ⟨t,passed,fun a b c e => (Execution.after (operation hit form (area _ (.head _)) ok_ read)).trans (eq a b c e)⟩

theorem walk (proof : Walk d q pc facts rs finish target)
    (ok : Safe ctx rs) (from_ : State ctx q s facts) :
    ∃ t, State ctx q t target ∧ Same p policy oracle q ctx.x.mem pc s finish t :=
  walkWith (fun _ _ _ => rfl) proof ok from_

theorem prepare (ok : d.seedFits x) : Safe (d.start x) [.seed,.init] := by
  simp [Safe,Rule.ready,Plan.start,ok]

theorem loads (ok : Ready d ctx.x) (lower : ctx.x.word d.initial ≤ ctx.i) (upper : ctx.i < ctx.x.words d.limit) :
    Safe ctx d.read := by
  intro r used
  rcases List.mem_append.mp used with load|cast
  · obtain ⟨s,member,h⟩ := List.mem_flatMap.mp load
    have bound := ok.read _ lower upper _ member
    unfold Lane.preflight at h
    split at h <;> simp at h
    · rcases h with rfl|rfl|rfl|rfl <;> first | exact bound | trivial
    · rcases h with rfl|rfl|rfl <;> first | exact bound | trivial
    · rcases h with rfl|rfl <;> first | exact bound | trivial
  · obtain ⟨s,member,rfl⟩ := List.mem_map.mp cast
    exact ok.read _ lower upper _ member

theorem commits : Safe ctx d.commit := by
  simp [Safe,Plan.commit,Rule.ready]
  rintro _ (⟨x,_,rfl⟩|rfl|rfl) <;> trivial

end ViveProofs.Arithmetic.Ambient.Region
