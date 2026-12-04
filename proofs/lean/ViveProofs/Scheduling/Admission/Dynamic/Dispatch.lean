-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Invocation
import ViveProofs.Concurrency.Serial.Dispatch

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather gather_right)
open ViveProofs.Concurrency.Serial (between secondSite merged restored resumed)
open Machine (frame findProc)

namespace Engine

variable (gate : Parallel.site f.proc f.pc = .ok site)
include gate

/-- Separate the ordinary return from a pair of calls on the
    original captures into two invocations and the continuation. -/
theorem parts (lo : e.Body p site.left.name) (ro : e.Body p site.right.name)
    (run : e.Passage p pol {f with pc := site.leftPC} stack start count (.returned tag slots) z) :
    ∃ lp rp l r ls rs x y i j k,
      findProc p site.left.name = .ok lp ∧ findProc p site.right.name = .ok rp ∧ i+j+k+2 = count ∧
      e.Passage p pol (frame lp (gather f.slots site.left)) [] start i (.returned l ls) x ∧
      e.Passage p pol (frame rp (gather f.slots site.right)) [] x j (.returned r rs) y ∧
      e.Passage p pol (resumed f site l r ls rs) stack y k (.returned tag slots) z := by
  obtain ⟨_,left⟩ := (ParallelReturn.site_calls _ _ _ gate).2.2.1
  obtain ⟨lp,i,rest,l,ls,x,lf,len,L,more⟩ :=
    invocation (f := {f with pc := site.leftPC}) (arm := site.left) left lo run
  change e.Passage p pol (between f site l ls) stack x rest _ z at more
  obtain ⟨_,right⟩ := secondSite gate l ls
  obtain ⟨rp,j,k,r,rs,y,rf,len',R,done⟩ := invocation (arm := site.right) right ro more
  have give : gather (between f site l ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
  rw [give] at R
  rw [merged] at done
  exact ⟨lp,rp,l,r,ls,rs,x,y,i,j,k,lf,rf,by omega,L,R,done⟩

theorem assemble (lf : findProc p site.left.name = .ok lp) (lo : lp.decl.nativeLeaf.isNone)
    (rf : findProc p site.right.name = .ok rp) (ro : rp.decl.nativeLeaf.isNone)
    (L : e.Passage p pol (frame lp (gather f.slots site.left)) [] start i (.returned l ls) x)
    (R : e.Passage p pol (frame rp (gather f.slots site.right)) [] x j (.returned r rs) y)
    (done : e.Passage p pol (resumed f site l r ls rs) stack y k out z) :
    e.Passage p pol {f with pc := site.leftPC} stack start (i+j+k+2) out z := by
  obtain ⟨_,left⟩ := (ParallelReturn.site_calls _ _ _ gate).2.2.1
  obtain ⟨_,right⟩ := secondSite gate l ls
  have give : gather (between f site l ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
  rw [←merged] at done
  rw [←give] at R
  rw [show i+j+k+2=i+(j+k+1)+1 by omega]
  exact composed (f := {f with pc := site.leftPC}) (arm := site.left) left lf lo L
    (composed (arm := site.right) right rf ro R done)

end Engine

variable (gate : Parallel.site f.proc f.pc = .ok site)
include gate

/-- Separate the ordinary return from a pair of calls on the
    original captures into two invocations and the continuation. -/
theorem parts (run : Passage p pol {f with pc := site.leftPC} stack start count (.returned tag slots) z) :
    ∃ lp rp l r ls rs x y i j k,
      findProc p site.left.name = .ok lp ∧ findProc p site.right.name = .ok rp ∧ i+j+k+2 = count ∧
      Passage p pol (frame lp (gather f.slots site.left)) [] start i (.returned l ls) x ∧
      Passage p pol (frame rp (gather f.slots site.right)) [] x j (.returned r rs) y ∧
      Passage p pol (resumed f site l r ls rs) stack y k (.returned tag slots) z :=
  Engine.parts gate Engine.fixed_body Engine.fixed_body run

theorem assemble (lf : findProc p site.left.name = .ok lp) (lo : lp.decl.nativeLeaf.isNone)
    (rf : findProc p site.right.name = .ok rp) (ro : rp.decl.nativeLeaf.isNone)
    (L : Passage p pol (frame lp (gather f.slots site.left)) [] start i (.returned l ls) x)
    (R : Passage p pol (frame rp (gather f.slots site.right)) [] x j (.returned r rs) y)
    (done : Passage p pol (resumed f site l r ls rs) stack y k out z) :
    Passage p pol {f with pc := site.leftPC} stack start (i+j+k+2) out z :=
  Engine.assemble (e := Engine.fixed) gate lf lo rf ro L R done

end ViveProofs.Scheduling.Admission.Dynamic
