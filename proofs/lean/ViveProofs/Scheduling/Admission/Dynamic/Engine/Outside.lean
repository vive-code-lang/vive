-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Invocation
import ViveProofs.Scheduling.Admission.Dynamic.Segment
import ViveProofs.Concurrency.Serial.Order

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions} {x : Memory × σ}
open Interference (Member)
open Serial (restored)
open Machine (frame findProc)
open Provider (save)

def Beyond (p : Checked) (name : String) (q : Frame) :=
  ¬Member p name q.proc ∧ ∀ ts args ws y n, q.proc.code[q.pc]? ≠ some (.step (.call name ts args ws) y n)

def Located (p : Checked) (target : Frame) := ∀ {q pc site}, q ∈ p.procs → Parallel.site q pc = .ok site →
  Beyond p site.left.name target ∧ Beyond p site.right.name target

theorem Path.started (path : e.Path p pol f stack x (i+1) q tail z) : ∃ next y, e.step p pol f stack x.1 x.2 next y := by
  cases path
  exact ⟨_,_,by assumption⟩

theorem Path.continued (path : e.Path p pol f stack x (i+1) q tail z)
    {y : Memory × σ} (first : e.step p pol f stack x.1 x.2 (.next g ks y.1) y.2) : e.Path p pol g ks y i q tail z := by
  cases path with
  | next act rest =>
    obtain ⟨eq,same⟩ := first.unique act
    obtain ⟨rfl,rfl,mem⟩ := Machine.Next.next.inj eq
    rw [Prod.ext mem same]
    exact rest

variable {arm : Parallel.Arm} (site : f.proc.code[f.pc]? = some (.step (.call arm.name types arm.slots []) y n))
include site

theorem path_invocation (body_ : e.Body p arm.name) (outside_ : Beyond p arm.name target)
    (run : e.Path p pol f stack x count target rest z) :
    ∃ child i j ok out mid, findProc p arm.name = .ok child ∧ i+j+1 = count ∧
      e.Passage p pol (frame child (gather f.slots arm)) [] x i (.returned ok out) mid ∧
      e.Path p pol (restored f arm (if ok then y else n) out) stack mid j target rest z := by
  cases count with
  | zero => cases run; exact (outside_.2 _ _ _ _ _ site).elim
  | succ count =>
    obtain ⟨_,_,go⟩ := run.started
    obtain ⟨q,sel,plain⟩ := resolve_step site body_ go
    have entered := run.continued (y := x) (enter site sel plain)
    have mem : Member p arm.name q := ⟨_,.root List.mem_cons_self,sel⟩
    have ok : Serial.Closed p (Member p arm.name) := fun loc at_ dest => loc.invokes at_ dest
    obtain ⟨i,j,b,out,m,rfl,first_,tail⟩ := entered.crossed (P := Member p arm.name) mem ok outside_.1
    exact ⟨q,i,j,b,out,m,sel,rfl,first_,tail⟩

theorem path_composed (child : findProc p arm.name = .ok q) (local_ : q.decl.nativeLeaf.isNone)
    (first_ : e.Passage p pol (frame q (gather f.slots arm)) [] x i (.returned ok out) mid)
    (tail : e.Path p pol (restored f arm (if ok then y else n) out) stack mid j target rest z) :
    e.Path p pol f stack x (i+j+1) target rest z :=
  .next (enter site child local_) (Path.after first_ tail)

end ViveProofs.Scheduling.Admission.Dynamic.Engine
