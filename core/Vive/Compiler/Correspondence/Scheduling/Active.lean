-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Calls
import Vive.Compiler.Correspondence.Scheduling.Resources

/-! One selected leaf either executes a local operation or launches two
    workers. The split creates private banks in the same order, leaves
    the same arguments in the caller, and partitions identical grants. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation World Task)

private theorem fork (c : Certificate p q root pace) (s : Activations p c.scope a b)
    (left : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart x n))
    (right : b.frame.proc.code[b.frame.pc]? = some (.step .joinStart x' n'))
    (one : Parallel.site a.frame.proc a.frame.pc = .ok g)
    (two : Parallel.site b.frame.proc b.frame.pc = .ok h)
    (workers : Fork p c.names a.frame.proc b.frame.proc a.frame.pc b.frame.pc g h)
    (no : (metadata a.frame.proc a.frame.pc).totalFork = false → Site p c.scope a.frame.proc b.frame.proc n n')
    (joins : ∀ u v, Site p c.scope a.frame.proc b.frame.proc (g.continuation u v) (h.continuation u v)) :
    Advance p c.scope Eq (Scheduler.active p cfg policy a w) (Scheduler.active q cfg policy b w) := by
  obtain ⟨l,r,li,ri,localL,localR,total,grant⟩ := workers
  obtain ⟨al,bl,l₁,l₂,ls⟩ := c.worker _ li localL
  obtain ⟨ar,br,r₁,r₂,rs⟩ := c.worker _ ri localR
  have cut : Capabilities.forkCut a.frame.proc g al.decl ar.decl =
      Capabilities.forkCut b.frame.proc h bl.decl br.decl := by
    rw [Capabilities.forkCut,Capabilities.forkCut,metadata_eq,metadata_eq,grant,
      ls.header.capabilities,rs.header.capabilities]
  simp only [Scheduler.active,hit left,hit right,metadata_eq,←total]
  split
  · rename_i denied
    have conditional : (metadata a.frame.proc a.frame.pc).totalFork = false := by
      simp at denied
      exact denied.2
    cases s with
    | at_ _ saved => exact ⟨.active (.at_ (no conditional) saved),rfl⟩
  · simp only [one,two,←l,←r,Machine.findProc,l₁,l₂,r₁,r₂,bind,Except.bind,pure,Except.pure,
      Machine.frame,cut,ls.header.locals,rs.header.locals]
    cases s with
    | at_ here saved =>
      dsimp only
      split
      · rfl
      · simp only [Link.entrySlots_eq ls.header.1,Link.entrySlots_eq rs.header.1]
        exact ⟨.joining (.at_ here saved) ⟨l,r,joins⟩ (.active (.at_ ls .nil)) (.active (.at_ rs .nil)),rfl⟩

private theorem allowed (h : plain op) (scope : Scope) : scope.refusal op = true := by
  unfold Scope.refusal; split <;> first | rfl | contradiction

private theorem work (cert : Certificate p q root pace) (s : Activations p cert.scope a b)
    (left : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (right : b.frame.proc.code[b.frame.pc]? = some (.step op z m))
    (notFork : op ≠ .joinStart) (attrs : Call cert.names a.frame.proc b.frame.proc a.frame.pc b.frame.pc op)
    (yes : Site p cert.scope a.frame.proc b.frame.proc y z)
    (no : cert.scope.refusal op → Site p cert.scope a.frame.proc b.frame.proc n m) :
    Advance p cert.scope Eq (Scheduler.active p cfg policy a w) (Scheduler.active q cfg policy b w) := by
  by_cases regular : plain op
  · have declined := no (allowed regular cert.scope)
    have action := primitive (q := q) (cfg := cfg) (policy := policy) (w := w) s left right yes declined regular
    simp only [Scheduler.active,hit left,hit right]
    split
    · rename_i e; cases e; exact bank s yes declined
    · rename_i e; cases e; exact protocol s yes declined
    · rename_i e; cases e
      cases s with
      | at_ _ saved =>
        split
        · exact ⟨.active (.at_ yes saved),rfl⟩
        · exact ⟨.active (.at_ declined saved),rfl⟩
    · rename_i e; cases e; contradiction
    · split <;> first | exact action | (rename_i e; cases e <;> simp_all)
  · unfold plain at regular
    split at regular
    · exact call cert s left right yes no attrs
    · contradiction

theorem Activations.site (pair : Activations p ns a b) :
    Site p ns a.frame.proc b.frame.proc a.frame.pc b.frame.pc := by
  cases pair with | at_ h _ => exact h

abbrev Ready (p : Checked) (scope : Scope) (a b : Activation) :=
  Rule p scope a.frame.proc b.frame.proc a.frame.pc b.frame.pc (Site p scope a.frame.proc b.frame.proc)

theorem activeReady (cert : Certificate p q root pace) (pair : Activations p cert.scope a b)
    (rule : Ready p cert.scope a b) :
    Advance p cert.scope Eq (Scheduler.active p cfg policy a w) (Scheduler.active q cfg policy b w) := by
  cases rule with
  | jump l r next =>
    rw [jump l,jump r]
    cases pair with | at_ _ saved => exact ⟨.active (.at_ next saved),rfl⟩
  | ret l r => exact ret pair l r
  | fault l r => exact fault pair l r
  | work l r ordinary call y n => exact work cert pair l r ordinary call y n
  | fork l r one two slots no joins => exact fork cert pair l r one two slots no joins

theorem active (cert : Certificate p q root) (pair : Activations p cert.scope a b) :
    Advance p cert.scope Eq (Scheduler.active p cfg policy a w) (Scheduler.active q cfg policy b w) :=
  activeReady cert pair pair.site.rule

end Vive.Compiler.Correspondence.Scheduling
