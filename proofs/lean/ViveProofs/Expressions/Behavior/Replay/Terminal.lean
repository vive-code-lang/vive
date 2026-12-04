-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Spec

/-! Two prefixes of a deterministic invocation that each reach a
    blocked instruction end in the same frame, stack and world. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Replay
open ViveProofs.Divergence (Configuration Continues)

private inductive Waiting (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) : Configuration σ → Configuration σ → Prop
  | here {a : Configuration σ} (wait : Provider.Blocked g policy o a.frame a.stack a.memory a.host) : Waiting g policy o a a
  | step {a b c : Configuration σ} (go : Continues g policy o a b) (tail : Waiting g policy o b c) : Waiting g policy o a c

variable {o : Provider.Oracle σ} {a b c : Configuration σ}

private theorem before (h : Provider.Prefix g policy o q xs m s f ks n k) (tail : Waiting g policy o ⟨f,ks,n,k⟩ a) :
    Waiting g policy o ⟨Machine.frame q xs,[],m,s⟩ a := by
  induction h with
  | begin => exact tail
  | next _ go ih => apply ih (.step _ tail); exact go

private theorem same (single : Provider.Functional o) (h : Waiting g policy o a b) (k : Waiting g policy o a c) : b = c := by
  induction h generalizing c with
  | here h =>
    cases k with
    | here _ => rfl
    | step move _ => exact (h move).elim
  | step go _ ih =>
    cases k with
    | here h => exact (h go).elim
    | step next rest =>
      have join {x y z : Configuration σ} (a : Continues g policy o x y) (b : Continues g policy o x z) : y = z := by
        cases y; cases z
        obtain ⟨eq,h⟩ := (Provider.Step.comparison a b).resolve_right (fun h => h.disagrees single)
        cases eq; cases h; rfl
      cases join go next
      exact ih rest

theorem terminal (single : Provider.Functional o)
    (a : Provider.Prefix g policy o q xs m s f ks n k) (b : Provider.Prefix g policy o q xs m s t ls j v)
    (x : Provider.Blocked g policy o f ks n k) (y : Provider.Blocked g policy o t ls j v) :
    f = t ∧ ks = ls ∧ n = j ∧ k = v := by
  exact Configuration.mk.inj (same (o := o) single (before a (.here x)) (before b (.here y)))

end Replay

end ViveProofs.Expressions.Behavior
