-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Frame
import Vive.Compiler.Correspondence.Equality

/-! Some fallible conversions write their result only in the
    last instruction before a normal return. A check on the
    selected body proves input preservation on either exit
    and output vacancy on refusal. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Trailing
open Reference Reference.Library
def destination : Op → Option (Option Nat)
  | .cmp .. => some none
  | .bin _ i .. | .set i .. | .scalar i .. => some (some i)
  | _ => none
def permitted (q : CheckedProc) (out y : Nat) : Option Nat → Bool
  | none => true
  | some i => decide (out<i) || (decide (out=i) && decide (q.code[y]?=some (.ret true)))
def legal (q : CheckedProc) (out : Nat) : Instr → Bool
  | .ret _ | .jump _ => true
  | .step op y _ => (destination op).any (permitted q out y)
  | _ => false
abbrev Tail (q : CheckedProc) (out : Nat) := q.code.toList.all (legal q out)
def written (s t : Slots) (d : Option Nat) (ok : Bool) :=
  ∀ i,t[i]?=s[i]? ∨ (d=some i ∧ ok=true)
private theorem unchanged (s) : written s s d ok := fun _=>.inl rfl
private theorem single (s : Slots) : written s (s.set! j v) (some j) true := by
  intro i;by_cases same : j=i
  · exact .inr ⟨congrArg some same,rfl⟩
  · left;rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same]
private theorem writes (e : destination op=some d) (ran : runOp pol s m op=.ok v) : written s v.slots d v.ok := by
  cases op <;> try contradiction
  case cmp =>
    obtain ⟨x,_,rest⟩ := Result.bind_ok ran
    obtain ⟨y,_,rest⟩ := Result.bind_ok rest
    cases Except.ok.inj rest;exact unchanged _
  case set =>
    cases e
    obtain ⟨x,_,r⟩ := Result.bind_ok ran
    cases Except.ok.inj r;exact single _
  case bin =>
    cases e
    obtain ⟨x,_,r⟩ := Result.bind_ok ran
    obtain ⟨y,_,r⟩ := Result.bind_ok r
    cases Except.ok.inj r;exact single _
  case scalar =>
    cases e
    obtain ⟨x,_,r⟩ := Result.bind_ok ran
    cases x <;> cases Except.ok.inj r
    · exact unchanged _
    · exact single _
private theorem current (ran : run p pol q m (n+1) pc s=.ok r) : ∃ op,q.code[pc]?=some op := by
  cases h : q.code[pc]? with
  | some i => exact ⟨i,rfl⟩
  | none =>
    obtain ⟨_,ok,_⟩ := Result.bind_ok ran
    simp [Machine.advance,h] at ok
private theorem operation (h : q.code[pc]?=some (.step op y z)) (e : destination op=some d)
    (ran : run p pol q m (n+1) pc s=.ok r) : ∃ eff,runOp pol s m op=.ok eff := by
  cases v : runOp pol s m op with
  | ok x => exact ⟨x,rfl⟩
  | error err =>
    obtain ⟨_,ok,_⟩ := Result.bind_ok ran
    cases op <;> try contradiction
    all_goals simp [Machine.advance,h,v,bind,Except.bind] at ok
theorem saved (valid : Tail q out) (inside : i≤out) (need : i<out ∨ tag=false)
    (ran : run p pol q m n pc s=.ok (.returned tag xs,m')) : xs[i]?=s[i]? := by
  induction n generalizing pc s m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨ins,site⟩ := current ran
    have ok : legal q out ins := by
      apply List.all_eq_true.mp valid
      exact List.mem_of_getElem? ((Array.getElem?_toList ..).trans site)
    cases ins <;> try contradiction
    case ret =>
      rw [ret site] at ran
      obtain ⟨_,eq⟩ := Machine.Stop.returned.inj (Prod.mk.inj (Except.ok.inj ran)).1
      rw [eq]
    case jump =>
      rw [jump site] at ran
      exact ih ran
    case step op y z =>
      cases e : destination op with
      | none => simp [legal,e] at ok
      | some d =>
        obtain ⟨⟨b,t,mem⟩,effect⟩ := operation site e ran
        rw [step site effect] at ran
        rw [ih ran]
        rcases writes e effect i with same|⟨written,did⟩
        · exact same
        · change b=true at did
          simp [legal,e,written,permitted] at ok
          rcases ok with h|⟨h,end_⟩
          · omega
          · have no : tag=false := need.resolve_left (by omega)
            rw [did,if_pos rfl,no] at ran
            cases n
            · contradiction
            · rw [ret end_] at ran
              cases (Machine.Stop.returned.inj (Prod.mk.inj (Except.ok.inj ran)).1).1
end Numbers.Trailing

end ViveProofs.Libraries.Authored
