-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Client.Token

/-! Interpret the symbolic call operands after creation,
    after the paired result, and after release. The
    original input word remains available throughout. -/
namespace Vive.Core.Reference.Library.TaskPair.Client

open Dialogue (Env)
open Cancellation (packed)
open Cooperative (job status)open Dialogue.Stages (bind)
open TaskGroup.Lane (arg scalar)
variable {e : Env} {key w : UInt64} {out : Effect}

def Original (e : Env) (n : Nat) (w : UInt64) := e.values n = args w
structure Ready (e : Env) (n : Nat) (key w : UInt64) : Prop where
  key_ : Prefix #[packed key] (e.values n)
  input_ : Original e (n+1) w

theorem Original.number (h : Original e n w) : scalar e n 0 = w := by
  change (match ((e.values n)[0]!).getD (.word 0) with | .word v => v | _ => 0) = w
  rw [h]; rfl

theorem Original.args (h : Original e n w) : e.slots (input n) = Client.args w := by
  change #[word (scalar e n 0),none] = _
  rw [h.number]; rfl

theorem Ready.bound (r : Ready e n key w) : Ready (bind e out) (n+1) key w := ⟨r.key_,r.input_⟩

private theorem keyAt (r : Ready e n key w) : some (arg e n 0) = packed key := by
  simp only [arg,r.key_.read 0 (show 0<1 by decide)]
  rfl

theorem Ready.available (r : Ready e n key w) : e.slots (Client.available n) = #[packed key] :=
  congrArg (fun x => #[x]) (keyAt r)

theorem Ready.pairs (r : Ready e n key w) : e.slots (pairArgs n) = Cooperative.inputs_ key w w := by
  let v := scalar e (n+1) 0
  change #[some (arg e n 0),some (job v),some (job v),none,none] = _
  rw [keyAt r,show v = w from r.input_.number]
  rfl

theorem Ready.receives (r : Ready e 1 key w) (s : Plan p q) (ran : Bool) :
    e.slots (s.values.reply ran (status w)) = Cooperative.resultSlots s.methods.pair.linked key w w ran := by
  cases ran
  · exact r.pairs
  change #[some (arg e 1 0),none,none,
    some (TaskGroup.Lane.outcome (status w) (job (scalar e 2 0))),
    some (TaskGroup.Lane.outcome (status w) (.word (s.values.right (status w))))] = _
  rw [keyAt r,r.input_.number]; rfl

theorem Ready.answer (r : Ready e 2 key w) (v : Values) (ran : Bool) :
    e.slots (v.out ran (status w)) = result w (v.answer ran w) := by
  change #[word (scalar e 3 0),word ((v.code ran (status w)).eval e)] = _
  have eq : scalar e 3 0 = w := r.input_.number
  rw [eq]
  cases ran
  · change #[word w,word (scalar e 3 0)] = _
    rw [eq]; rfl
  by_cases no : w = 0
  · rw [no] at eq ⊢
    change #[word 0,word ((scalar e 3 0 + v.extra) + v.miss)] = _
    rw [eq,UInt64.zero_add]; rfl
  · have ok : status w := by simp [status,no]
    simp only [Values.code,Values.answer,Bool.not_true,Bool.false_eq_true,ok,↓reduceIte]
    change #[word w,word (scalar e 3 0 + v.hit)] = _
    rw [eq]; rfl

end Vive.Core.Reference.Library.TaskPair.Client
