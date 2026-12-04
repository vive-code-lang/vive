-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interactions.Meaning

/-! One finite public prefix has a reached physical location with
    the same host state. In a replay that state includes the exact
    number of native receipts consumed so far. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Interactions
open Reference Lexical.Owned.Exact
open ViveProofs.Expressions.History (Journal Span Tracked CompleteAt replay cut)
open ViveProofs.Ownership.Divergence (Busy Possible)

open ViveProofs.Divergence (Segment)
open ViveProofs.Ownership.Divergence (config step)

theorem valid (h : Provider.Supplies g oracle condition) : Provider.Supplies g (replay oracle t) condition := by
  intro n q leaf found declared args m state out k reply
  exact h n q leaf found declared args m _ out _ reply.1

def session (ctx : Session g σ) (t : Journal σ) : Session g (σ × Nat) :=
  {ctx with oracle := replay ctx.oracle t, supplier := valid ctx.supplier, host := (ctx.host,0)}

private theorem after_ (a : Segment p policy o x y) (b : Segment p policy o y z) : Segment p policy o x z := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head (ih b)

private theorem reach {ctx : Session g σ} (path : Paths.Walk (Paths.Step p ctx) a es b) (ks : List Machine.Continuation) :
    ∃ stack, Segment g ctx.policy ctx.oracle (config a ks) (config b stack) := by
  induction path generalizing ks with
  | here => exact ⟨ks,.nil⟩
  | cons r _ ih =>
    obtain ⟨_,start⟩ := step r ks
    obtain ⟨_,rest⟩ := ih _
    exact ⟨_,after_ start.segment rest⟩

variable {p : Body} {ctx : Session g σ} {t : Journal σ}

theorem arrive (family : Family p g) (active : Paths.Active p (session ctx t) a) (ks : List Machine.Continuation)
    (path : Paths.Walk (move p g ctx.policy ctx.oracle t) (a.expose p) trace focus) :
    ∃ b stack, b.expose p = focus ∧ Paths.Active p (session ctx t) b ∧
      Segment g ctx.policy (replay ctx.oracle t) (config a ks) (config b stack) := by
  obtain ⟨b,physical,rfl⟩ := path.target family active rfl
  obtain ⟨stack,segment⟩ := reach physical ks
  exact ⟨b,stack,rfl,physical.active family active,segment⟩

private theorem collect (s : Nat → Paths.Focus (σ × Nat)) (moves : ∀ n, tick p g policy o t (s n) (s (n+1))) (k i : Nat) :
    ∃ trace, Paths.Walk (move p g policy o t) (s i) trace (s (i+k)) := by
  induction k generalizing i with
  | zero => exact ⟨[],.here⟩
  | succ k ih =>
    obtain ⟨_,prev⟩ := moves i
    obtain ⟨_,next⟩ := ih (i+1)
    rw [show i+(k+1)=i+1+k by omega]
    exact ⟨_,.cons prev next⟩

theorem reaches (stream : Tracked (tick p g policy o t) index t x) (has : (t k).isSome) :
    ∃ events b, Paths.Walk (move p g policy o t) x events b ∧ k < index b := by
  obtain ⟨run,rfl,moves,seen⟩ := stream
  obtain ⟨n,hit⟩ := seen k has
  obtain ⟨trace,go⟩ := collect run moves n 0
  rw [Nat.zero_add] at go
  exact ⟨trace,run n,go,hit⟩

end Interactions

end ViveProofs.Expressions.Resources
