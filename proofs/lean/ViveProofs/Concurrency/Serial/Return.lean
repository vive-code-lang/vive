-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Replay
import ViveProofs.Concurrency.Serial.Sections

/-! A completed left-priority path yields a serial return with the
    same memory. Each collected join costs one additional serial
    instruction, because the serial runner performs two calls. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine
open Confluence (Thread Job)
open Interference (State Move)

private theorem first (s : pulse act (current f stack m) v) : act ⟨f,stack⟩ m = .ok v := by
  obtain ⟨t,n⟩ := v
  change Move act 0 (.live ⟨f,stack⟩) m t n at s
  cases s; assumption

private theorem equal (s : pulse act x y) (r : pulse act x z) : y = z :=
  Prod.ext (s.unique r).1 (s.unique r).2

private theorem resolve {f : Frame} (gate : Parallel.site f.proc f.pc = .ok site) (start : enabled policy f)
    (ran : Interference.advance p cfg policy ⟨f,stack⟩ m = .ok v) :
    ∃ lp rp, findProc p site.left.name = .ok lp ∧ findProc p site.right.name = .ok rp := by
  have pc := (ParallelReturn.site_calls _ _ _ gate).2.1
  unfold enabled at start
  simp only [Interference.advance,pc,Confluence.fork,negate,start,Bool.not_true,Bool.false_eq_true,if_false,
    gate,Confluence.child,bind,Except.bind] at ran
  cases l : findProc p site.left.name with
  | error _ => simp [l,Except.map,pure,Except.pure] at ran
  | ok lp =>
    cases r : findProc p site.right.name with
    | error _ => simp [l,r,Except.map,pure,Except.pure] at ran
    | ok rp => exact ⟨lp,rp,rfl,rfl⟩

private theorem native (closed : p.procs.all (·.decl.nativeLeaf.isNone)) (found : findProc p name = .ok q) :
    q.decl.nativeLeaf.isSome = false := by
  have member := List.mem_of_find?_eq_some (Interleaving.procedure found)
  simpa using List.all_eq_true.mp closed q member

theorem reconstruct {p : Checked} (ok : replayable p) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (before : Known p f stack) (chain : ordered p cfg policy (current f stack m) count (stop result_ slots z)) :
    ∃ k, 4*k+1 ≤ 5*count ∧ exec p policy k f stack m = .ok (.returned result_ slots,z) := by
  induction count using Nat.strongRecOn generalizing f stack m result_ slots z with
  | ind count ih =>
    cases chain with
    | @next _ target n _ step tail =>
      have go := first step
      cases pc : f.proc.code[f.pc]?
      · simp [Interference.advance,pc,Machine.advance,Except.map,bind,Except.bind,throw] at go
      rcases ordinary (replayable.site ok before.1 pc) pc with plain | ⟨y,u,rfl⟩
      · rw [Interference.agrees (a := ⟨f,stack⟩) pc plain] at go
        cases moved : Machine.advance p policy f stack m <;> simp only [moved,Except.map] at go
        · contradiction
        cases go
        rename_i out
        cases out with
        | stop s after =>
          obtain ⟨_,eq⟩ := finished tail
          cases eq
          exact ⟨1,by omega,by rw [exec,moved]; rfl⟩
        | next =>
          obtain ⟨k,le,last⟩ := ih n (by omega) (before.next ok moved) tail
          exact ⟨k+1,by omega,by rw [exec,moved]; exact last⟩
      · obtain ⟨site,gate,guard⟩ := replayable.fork ok before.1 pc
        cases pc.symm.trans (ParallelReturn.site_calls _ _ _ gate).2.1
        cases enabled_ : enabled policy f
        · have no := (Bool.or_eq_false_iff.mp enabled_).1
          rw [equal step (deny gate enabled_)] at tail
          have known : Known p {f with pc := site.unstarted} stack := before
          obtain ⟨k,le,last⟩ := ih n (by omega) known tail
          refine ⟨k+1,by omega,?_⟩
          rw [exec,ParallelReturn.site_dispatch p policy f gate,no]
          exact last
        · obtain ⟨lp,rp,lf,rf⟩ := resolve gate enabled_ go
          rw [equal step (launch gate enabled_ lf rf)] at tail
          obtain ⟨i,j,k,l,r,ls,rs,m₁,m₂,size,left,right,rest⟩ := split tail
          obtain ⟨a,al,one⟩ := ih i (by omega) (Known.entry lf) left
          obtain ⟨b,bl,two⟩ := ih j (by omega) (Known.entry rf) right
          have known : Known p (resumed f site l r ls rs) stack := before
          obtain ⟨c,cl,last⟩ := ih k (by omega) known rest
          have run := assemble gate lf (native closed lf) rf (native closed rf) one two last
          refine ⟨a+1+(b+1+c)+1,by omega,?_⟩
          rw [exec,ParallelReturn.site_dispatch p policy f gate,Interleaving.serial_start guard enabled_]
          exact run

end ViveProofs.Concurrency.Serial
