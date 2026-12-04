-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Determinism
import ViveProofs.Expressions.Behavior.Replay.Criterion

/-! For any observed source behavior, the public receipt
    list or stream determines whether the compiled entry can
    replay it with another provider. If the old behavior ended
    blocked, the replacement must also leave its final pending
    request unanswered. A source certificate can transfer the
    criterion to a separately selected worker. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

open Replay (Supports)
variable {o u : Provider.Oracle σ} {src second left : Observation α σ → Prop} {ports : CheckedProc → Interface α} {w z v : World σ}

theorem Guarantee.replay (claim : Guarantee o src (compiled build name ports policy o w)) (seen : src obs) :
    compiled build name ports policy u w obs ↔ Supports src u obs := by
  obtain ⟨g,p,n,q,built,chosen,found,run⟩ := (claim.same obs).mp seen
  have equal : src = reference p policy o q (ports q) w :=
    funext fun e => propext ((claim.same e).trans (selected built chosen found))
  rw [selected built chosen found,Replay.reproduces run,←equal]

theorem Guarantee.replacement (claim : Guarantee o src (compiled build name ports policy o w))
    (other : Guarantee u second (compiled build name ports policy u w)) (seen : src obs) :
    second obs ↔ Supports src u obs :=
  (other.same obs).trans (claim.replay seen)

theorem Guarantee.relink (original : Guarantee o src left) (renewed : Guarantee o src (compiled build name ports policy o w))
    (seen : left obs) : compiled build name ports policy u w obs ↔ Supports src u obs :=
  renewed.replay ((original.same obs).mpr seen)

theorem Guarantee.next (claim : Guarantee o src (compiled build name ports policy o w))
    (first : src (.at_ log (.request key args) z)) (another : compiled build name ports policy u w (.at_ log (.request k ys) v)) :
    key = k ∧ args = ys ∧ z = v := by
  obtain ⟨g,p,n,q,built,chosen,found,run⟩ := (claim.same _).mp first
  exact Replay.request_unique run ((selected built chosen found).mp another)

end ViveProofs.Expressions.Behavior
