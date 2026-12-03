-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Rule
import Vive.Compiler.ValueABI.Results.Traversal

/-!
# Induction over loop headers

Between headers, follow the concrete worker and its callees. At a
header, establish its invariant and use the induction hypothesis. A
header's own proof starts by taking one genuine instruction, so every
later use of a header assertion has strictly less instruction fuel.
-/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine Frontier

structure Header where
  pc : Nat
  invariant : Invariant

def Header.site (h : Header) (entry : Plan) : Site entry := ⟨h.pc,h.invariant.binding entry⟩

structure Problem (entry : Plan) where
  graph : Checked
  calls : Contracts graph
  proc : CheckedProc
  shape : Shape
  declared : shape.valid
  base : Nat
  order : List Nat

namespace Problem
variable {entry : Plan} (p : Problem entry) (hs : List Header) {s : Site entry}

def Within (limit pc : Nat) (slots : Slots) :=
  ∀ {policy m fuel final out}, fuel < limit → exec p.graph policy fuel ⟨p.proc,pc,slots⟩ [] m =
    .ok (.returned true out,final) → Encoded p.shape out p.base

def Standing (limit : Nat) := ∀ h ∈ hs, At (p.Within limit) (h.site entry)

def Under (extra pc : Nat) (slots : Slots) := ∀ n, p.Standing hs n → p.Within (n+extra) pc slots

private theorem strengthen (r : Produces p.graph p.proc p.shape p.base s ∨ Delegates p.graph p.proc s ts)
    (remaining : ∀ t ∈ ts, At (p.Under hs 0) t) : At (p.Under hs 1) s := by
  intro w slots known n ready policy m fuel final out bound ran
  rcases r with exit | more
  · exact exit known ran
  · obtain ⟨t,hit,k,_,_,small,⟨_,after⟩,step⟩ := more known ran
    exact remaining t hit after n ready (by omega) step

private theorem weak (h : At (p.Under hs 1) s) : At (p.Under hs 0) s := by
  intro w slots held n ready policy m fuel final out less run
  exact h held n ready (by omega) run

private theorem restart (hit : h ∈ hs) (eq : h.pc = s.pc) (ok : h.invariant.applies s.bound) :
    At (p.Under hs 0) s := by
  intro w slots held n ready
  obtain ⟨_,incoming⟩ := Invariant.covers held ok
  rw [← eq]
  exact ready h hit incoming

private theorem allBudgets (each : ∀ h ∈ hs, At (p.Under hs 1) (h.site entry)) : ∀ n, p.Standing hs n := by
  intro n
  induction n with
  | zero => intro h mem w slots known pol m fuel final out impossible; omega
  | succ n ih => exact fun h mem _ _ known => each h mem known n ih

private theorem conclude (each : ∀ h ∈ hs, At (p.Under hs 1) (h.site entry)) (root : At (p.Under hs 0) s) :
    Produces p.graph p.proc p.shape p.base s := by
  intro w slots known pol m fuel final out ran
  exact root known (fuel+1) (p.allBudgets hs each _) (Nat.lt_succ_self _) ran

private def next (s : Site entry) := (rule p.graph p.calls p.proc p.shape p.declared p.base s).mapError Issue.failure

private def inspect : Paths entry (p.Under hs 0) := fun s =>
  match at_ : hs.find? (fun h => h.pc == s.pc) with
  | some h =>
    if applies : h.invariant.applies s.bound then
      have same := List.find?_some at_
      .ok ⟨[],fun _ => p.restart hs (List.mem_of_find?_eq_some at_) (eq_of_beq same) applies⟩
    else .error (.refine s.pc (h.invariant.refine s.bound))
  | none => do
    let ⟨ts,move⟩ ← p.next s
    return ⟨ts,fun ok => p.weak hs (p.strengthen hs move ok)⟩

private def remaining (ss : List (Site entry)) := traverse (p.inspect hs) p.proc.code.size p.order ss

private def headers : (todo : List Header) → Attempt (PLift (∀ h ∈ todo, At (p.Under hs 1) (h.site entry)))
  | [] => .ok ⟨by simp⟩
  | h::hs' => do
    let ⟨ts,continued⟩ ← p.next (h.site entry)
    let step ← p.remaining hs ts
    let tail ← headers hs'
    return ⟨List.forall_mem_cons.mpr ⟨p.strengthen hs continued step.down,tail.down⟩⟩

def verify (s : Site entry) : Attempt (PLift (Produces p.graph p.proc p.shape p.base s)) := do
  let root ← p.remaining hs [s]
  let all ← p.headers hs hs
  return ⟨p.conclude hs all.down (root.down s (.head _))⟩

end Problem
end Vive.Compiler.ValueABI.Results
