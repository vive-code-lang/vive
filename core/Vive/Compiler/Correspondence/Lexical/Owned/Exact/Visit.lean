-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Advance

/-!
# One silent visit

Symbolic transfers prove the loop index advanced on every silent
path returning to its head. An already settled location ends a
visit. The rejected edge of a final variant test is omitted only
with the same exhaustion proof used by the static rank.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

namespace Progress
variable {g : Checked} {q : CheckedProc} {head : Counter} {pc : Nat}

structure Table (g : Checked) (q : CheckedProc) where
  positions : List Nat
  known : Covered g q positions

def Table.closed (table : Table g q) (pc : Nat) : Option (PLift (Settled g q pc)) :=
  if hit : pc ∈ table.positions then some ⟨table.known _ hit⟩ else
    match site : q.code[pc]? with
    | none => some ⟨Settled.successors fun _ found => by rw [site] at found; cases found⟩
    | some ins =>
      if all : ∀ dst ∈ edges g q pc ins, dst ∈ table.positions then
        some ⟨Settled.successors (by
          intro _ found dst where_
          cases Option.some.inj (site.symm.trans found)
          exact table.known dst (all dst where_))⟩
      else none

private theorem Valid.jump (site : q.code[pc]? = some (.jump next)) (tail : Valid g q head next regs facts) :
    Valid g q head pc regs facts := by
  intro _ _ state known loop
  constructor
  intro _ step
  cases step with
  | jump _ found => cases Option.some.inj (site.symm.trans found); exact tail state known loop
  | op _ found => rw [site] at found; cases found

private theorem next_step {op : Op} (site : q.code[pc]? = some (.step op y n))
    (next : ∀ {policy : RunPolicy} {m out}, runOp policy s m op = .ok out →
      (if out.ok then y else n) ∈ edges g q pc (.step op y n) → Finite g q (if out.ok then y else n) out.slots) :
    Finite g q pc s := by
  constructor
  intro _ step
  cases step with
  | jump _ found => rw [site] at found; cases found
  | op _ found ran listed => cases Option.some.inj (site.symm.trans found); exact next ran listed

private theorem Valid.transfer (site : q.code[pc]? = some (.step op y n)) (checked : Marked.transfer regs op = some (bit,after_))
    (tail : Valid g q head (if bit then y else n) after_ facts) : Valid g q head pc regs facts := by
  intro _ _ state known loop
  apply next_step site
  intro _ _ _ ran _
  obtain ⟨rfl,agreed⟩ := state.transfer checked ran
  exact tail agreed known loop

private abbrev Check (g : Checked) (q : CheckedProc) (head : Counter) (pc : Nat) (regs : Registers) (facts : Facts) :=
  Result (PLift (Valid g q head pc regs facts))

private def checkBranch (next : ∀ pc regs facts, Check g q head pc regs facts)
    (fact : Facts) (site : q.code[pc]? = some (.step op y n)) (check : inspect regs op = some (t,after_)) :
    Check g q head pc regs fact := do
  let hint := t.known fact
  let possible := fun (b : Bool) => hint.getD b == b && decide ((if b then y else n) ∈ edges g q pc (.step op y n))
  let rest ← Marked.branches possible fun b => next (if b then y else n) (if b then after_ else regs) ((t,b)::fact)
  return ⟨by
    intro _ _ state known loop
    apply next_step site
    intro _ _ out ran listed
    obtain ⟨value,slots⟩ := state.inspects check ran
    have ok : hint.getD out.ok == out.ok := permitted (fun _ h => Option.some.inj (value.symm.trans (Test.known_sound known h)))
    exact rest.down _ (Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true listed⟩) slots (known.add value) loop⟩

private def checkInstr (next : ∀ pc regs facts, Check g q head pc regs facts) (pc : Nat) (regs : Registers) (facts : Facts) :
    Check g q head pc regs facts :=
  match site : q.code[pc]? with
  | some (.jump dst) => do
    let tail ← next dst regs facts
    return ⟨Valid.jump site tail.down⟩
  | some (.step op y n) =>
    match test : inspect regs op with
    | some (_,_) => checkBranch next facts site test
    | none =>
      match check : Marked.transfer regs op with
      | some (bit,after_) => do
        let tail ← next (if bit then y else n) after_ facts
        return ⟨Valid.transfer site check tail.down⟩
      | none => .error "unsupported step before index advance"
  | _ => .error "missing step before index advance"

private def visit (table : Table g q) (head : Counter) : Nat → (pc : Nat) → (r : Registers) → (facts : Facts) →
    Check g q head pc r facts
  | 0,_,_,_ => .error "unrecognized cycle"
  | fuel+1,pc,r,fs =>
    if here : pc = head.pc then
      if moved : head.advanced r fs then .ok ⟨by subst pc; exact Valid.again moved⟩ else .error "missing index advance"
    else match table.closed pc with
      | some valid => .ok ⟨Valid.settled valid.down⟩
      | none => checkInstr (visit table head fuel) pc r fs

def checkHeader (table : Table g q) (head : Counter) : Result (PLift (Settled g q head.pc)) := do
  let rs := Registers.start q.decl.slots.length
  let ok ← checkInstr (visit table head q.code.size) head.pc rs []
  return ⟨Valid.header ok.down⟩

end Progress

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
