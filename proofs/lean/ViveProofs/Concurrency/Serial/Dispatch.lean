-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.WorkerExecution
import ViveProofs.Concurrency.Serial.Sites
import Vive.Core.Reference.Library.Execution

/-! Invert the two serial calls of a recognized fork. A refused
    worker selects the right arm's corresponding continuation. Both
    invocations receive their pre-launch captures and the caller
    resumes with exactly the slots of a scheduled collection. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine
open Interleaving (gather gather_right)

def parked (f : Frame) (site : Parallel.Site) :=
  {f with slots := moveArgs f.slots (site.left.slots ++ site.right.slots)}

def resumed (f : Frame) (site : Parallel.Site) (l r : Bool) (ls rs : Slots) :=
  {f with slots := restoreArgs (restoreArgs (parked f site).slots site.left.slots ls) site.right.slots rs,
          pc := site.continuation l r}

def between (f : Frame) (site : Parallel.Site) (left : Bool) (out : Slots) :=
  restored f site.left (if left then site.rightYes else site.rightNo) out

def rightSuccess (site : Parallel.Site) (left : Bool) := if left then site.both else site.rightOnly
def rightFailure (site : Parallel.Site) (left : Bool) := if left then site.leftOnly else site.neither

theorem merged (f : Frame) (site : Parallel.Site) (left right : Bool) (xs ys : Slots) :
    restored (between f site left xs) site.right (if right then rightSuccess site left else rightFailure site left) ys =
      resumed f site left right xs ys := by
  simp only [restored,between,resumed,parked,ParallelReturn.joined_slots]
  cases left <;> cases right <;> rfl

theorem secondSite {f : Frame} (gate : Parallel.site f.proc f.pc = .ok site) (l : Bool) (ls : Slots) :
    ∃ types, (between f site l ls).proc.code[(between f site l ls).pc]? =
      some (.step (.call site.right.name types site.right.slots []) (rightSuccess site l) (rightFailure site l)) := by
  obtain ⟨types,_,_⟩ := (ParallelReturn.site_calls _ _ _ gate).2.2.2
  exact ⟨types,by cases l <;> assumption⟩

theorem parts {f : Frame} (gate : Parallel.site f.proc f.pc = .ok site)
    (quiet : Quiet p site.left.name ∧ Quiet p site.right.name)
    (run : exec p policy fuel {f with pc := site.leftPC} stack m = .ok (result,z)) :
    ∃ lp rp l r ls rs m₁ m₂ i j k,
      findProc p site.left.name = .ok lp ∧ findProc p site.right.name = .ok rp ∧ i+j+k+2 = fuel ∧
      exec p policy i (frame lp (gather f.slots site.left)) [] m = .ok (.returned l ls,m₁) ∧
      exec p policy j (frame rp (gather f.slots site.right)) [] m₁ = .ok (.returned r rs,m₂) ∧
      exec p policy k (resumed f site l r ls rs) stack m₂ = .ok (result,z) := by
  obtain ⟨_,left⟩ := (ParallelReturn.site_calls _ _ _ gate).2.2.1
  obtain ⟨lp,i,rest,l,ls,m₁,lf,len,L,more⟩ :=
    invocation (f := {f with pc := site.leftPC}) (arm := site.left) quiet.1 left run
  change exec p policy rest (between f site l ls) stack m₁ = _ at more
  obtain ⟨_,right⟩ := secondSite gate l ls
  obtain ⟨rp,j,k,r,rs,m₂,rf,len',R,done⟩ := invocation (arm := site.right) quiet.2 right more
  have give : gather (between f site l ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
  rw [give] at R
  rw [merged] at done
  exact ⟨lp,rp,l,r,ls,rs,m₁,m₂,i,j,k,lf,rf,by omega,L,R,done⟩

private theorem composed {arm : Parallel.Arm} (site : f.proc.code[f.pc]? = some (.step (.call arm.name types arm.slots []) y n))
    (child : findProc p arm.name = .ok q) (plain : q.decl.nativeLeaf.isSome = false)
    (inside : exec p policy i (frame q (gather f.slots arm)) [] m = .ok (.returned b out,u))
    (more : exec p policy j (restored f arm (if b then y else n) out) stack u = .ok result_) :
    exec p policy (i+1+j) f stack m = .ok result_ := by
  obtain ⟨k,_,back⟩ := ParallelReturn.whole_argument_call_exec f site q child plain i m _ u inside stack
  rw [back j]
  exact Library.more more (by omega)

theorem assemble {f : Frame} (gate : Parallel.site f.proc f.pc = .ok site)
    (lf : findProc p site.left.name = .ok lp) (lo : lp.decl.nativeLeaf.isSome = false)
    (rf : findProc p site.right.name = .ok rp) (ro : rp.decl.nativeLeaf.isSome = false)
    (L : exec p policy i (frame lp (gather f.slots site.left)) [] m = .ok (.returned l ls,m₁))
    (R : exec p policy j (frame rp (gather f.slots site.right)) [] m₁ = .ok (.returned r rs,m₂))
    (done : exec p policy k (resumed f site l r ls rs) stack m₂ = .ok result_) :
    exec p policy (i+1+(j+1+k)) {f with pc := site.leftPC} stack m = .ok result_ := by
  obtain ⟨_,left⟩ := (ParallelReturn.site_calls _ _ _ gate).2.2.1
  obtain ⟨_,right⟩ := secondSite gate l ls
  have give : gather (between f site l ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
  rw [←merged] at done
  rw [←give] at R
  exact composed (f := {f with pc := site.leftPC}) (arm := site.left) left lf lo L
    (composed (arm := site.right) right rf ro R done)

end ViveProofs.Concurrency.Serial
