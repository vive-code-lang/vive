-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Frontier
import Vive.Compiler.ValueABI.Results.Invoke

/-! At every supported return the physical slots contain a complete
canonical encoding. The proof is partial correctness for the concrete
worker, quantified over all actual incoming words and machine budgets. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine
variable {q : CheckedProc} {entry : Plan} {s : Site entry}

def Complete (g : Checked) (q : CheckedProc) (shape : Shape) (base pc : Nat) (slots : Slots) :=
  ∀ {pol m fuel final out}, exec g pol fuel ⟨q,pc,slots⟩ [] m = .ok (.returned true out,final) →
    Encoded shape out base

abbrev Produces (g : Checked) (q : CheckedProc) (shape : Shape) (base : Nat) (s : Site entry) :=
  Frontier.At (Complete g q shape base) s

theorem Advances.delegates (stage : Advances q s nexts) : Delegates g q s nexts := by
  intro w slots known pol m fuel out final ran
  cases fuel with
  | zero => cases ran
  | succ k =>
    obtain ⟨t,hit,slots',z,holds,executes⟩ := stage _ _ known
    rw [exec,executes] at ran
    exact ⟨t,hit,k,slots',m,Nat.lt_succ_self k,⟨z,holds⟩,ran⟩

theorem success (site : q.code[s.pc]? = some (.ret true)) (declared : shape.valid)
    (ok : proves s.bound.context shape base s.bound.homes s.bound.facts) : Produces g q shape base s := by
  intro w slots known pol m fuel final out ran
  cases fuel with
  | zero => cases ran
  | succ k =>
    simp only [exec,advance,site,pure_bind] at ran
    cases ran
    exact proves_sound shape declared ok known.env known.context known.path

theorem refusal (site : q.code[s.pc]? = some (.ret false)) : Produces g q shape base s := by
  intro _ _ _ _ _ fuel _ _ ran
  cases fuel <;> simp [exec,advance,site,pure,Except.pure,bind,Except.bind,throw,Except.error] at ran

theorem fault (site : q.code[s.pc]? = some .fault) : Produces g q shape base s := by
  intro _ _ _ _ _ fuel _ _ ran
  cases fuel <;> simp [exec,advance,site,pure,Except.pure,bind,Except.bind,throw,Except.error] at ran

private def read (s : Site entry) (x : Arg) : Verdict {v // operand s.bound.homes x = some v} :=
  match operand s.bound.homes x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error ⟨s.pc,"unknown input word"⟩

def step (q : CheckedProc) (s : Site entry) (ins : Instr) (loc : q.code[s.pc]? = some ins) :
    Verdict {next // Advances q s next} :=
  match ins with
  | .jump _ => .ok ⟨_,jump loc⟩
  | .step (.clear _) .. => .ok ⟨_,clear loc⟩
  | .step (.set _ x) .. => do
    let ⟨_,known⟩ ← read s x
    return ⟨_,assign loc known⟩
  | .step (.bin _ _ x y) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    return ⟨_,binary loc a b⟩
  | .step (.select _ _ x y yes no) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    let ⟨_,l⟩ ← read s yes
    let ⟨_,r⟩ ← read s no
    return ⟨_,choose loc a b l r⟩
  | .step (.divmod _ _ x y) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    return ⟨_,divmod loc a b⟩
  | .step (.cmp _ x y) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    return ⟨_,compare loc a b⟩
  | _ => .error ⟨s.pc,"instruction outside the word result rules"⟩

def rule (g : Checked) (available : Contracts g) (q : CheckedProc) (shape : Shape)
    (declared : shape.valid) (base : Nat) (s : Site entry) :
    Verdict {next // Produces g q shape base s ∨ Delegates g q s next} :=
  match site : q.code[s.pc]? with
  | none => .error ⟨s.pc,"missing instruction"⟩
  | some (.ret true) =>
    if h : proves s.bound.context shape base s.bound.homes s.bound.facts then .ok ⟨[],.inl (success site declared h)⟩
    else .error ⟨s.pc,"cannot establish a canonical result at this return"⟩
  | some (.ret false) => .ok ⟨[],.inl (refusal site)⟩
  | some .fault => .ok ⟨[],.inl (fault site)⟩
  | some (.step (.call _ _ _ []) ..) => do
    let ⟨next,call⟩ ← invoke g available q s site
    return ⟨next,.inr call⟩
  | some instr => do
    let ⟨next,moves⟩ ← step q s instr site
    return ⟨next,.inr (Advances.delegates moves)⟩

end Vive.Compiler.ValueABI.Results
