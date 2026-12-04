-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Outside
import ViveProofs.Concurrency.Serial.Dispatch

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather gather_right)
open ViveProofs.Concurrency.Serial (between secondSite merged restored resumed)
open Machine (frame findProc)

variable (gate : Parallel.site f.proc f.pc = .ok site)
include gate

/-- A prefix reaching beyond both worker invocations includes
    their complete returns and the resumed caller prefix. -/
theorem divided (lo : e.Body p site.left.name) (ro : e.Body p site.right.name)
    (Lout : Beyond p site.left.name target) (Rout : Beyond p site.right.name target)
    (run : e.Path p pol {f with pc := site.leftPC} stack start count target finish z) :
    ∃ lp rp l r ls rs x y i j k,
      findProc p site.left.name = .ok lp ∧ findProc p site.right.name = .ok rp ∧ i+j+k+2 = count ∧
      e.Passage p pol (frame lp (gather f.slots site.left)) [] start i (.returned l ls) x ∧
      e.Passage p pol (frame rp (gather f.slots site.right)) [] x j (.returned r rs) y ∧
      e.Path p pol (resumed f site l r ls rs) stack y k target finish z := by
  obtain ⟨_,left⟩ := (ParallelReturn.site_calls _ _ _ gate).2.2.1
  obtain ⟨lp,i,rest,l,ls,x,lf,len,L,more⟩ :=
    path_invocation (f := {f with pc := site.leftPC}) (arm := site.left) left lo Lout run
  change e.Path p pol (between f site l ls) stack x rest target finish z at more
  obtain ⟨_,right⟩ := secondSite gate l ls
  obtain ⟨rp,j,k,r,rs,y,rf,len',R,done⟩ := path_invocation (arm := site.right) right ro Rout more
  have give : gather (between f site l ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
  rw [give] at R
  rw [merged] at done
  exact ⟨lp,rp,l,r,ls,rs,x,y,i,j,k,lf,rf,by omega,L,R,done⟩

theorem restored_path (lf : findProc p site.left.name = .ok lp) (lo : lp.decl.nativeLeaf.isNone)
    (rf : findProc p site.right.name = .ok rp) (ro : rp.decl.nativeLeaf.isNone)
    (L : e.Passage p pol (frame lp (gather f.slots site.left)) [] start i (.returned l ls) x)
    (R : e.Passage p pol (frame rp (gather f.slots site.right)) [] x j (.returned r rs) y)
    (done : e.Path p pol (resumed f site l r ls rs) stack y k target finish z) :
    e.Path p pol {f with pc := site.leftPC} stack start (i+j+k+2) target finish z := by
  obtain ⟨_,left⟩ := (ParallelReturn.site_calls _ _ _ gate).2.2.1
  obtain ⟨_,right⟩ := secondSite gate l ls
  have give : gather (between f site l ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
  rw [←merged] at done
  rw [←give] at R
  rw [show i+j+k+2=i+(j+k+1)+1 by omega]
  exact path_composed (f := {f with pc := site.leftPC}) (arm := site.left) left lf lo L
    (path_composed (arm := site.right) right rf ro R done)

end ViveProofs.Scheduling.Admission.Dynamic.Engine
