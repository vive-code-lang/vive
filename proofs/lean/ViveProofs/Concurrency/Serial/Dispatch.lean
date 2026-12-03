-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Sites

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

private def between (f : Frame) (site : Parallel.Site) (left : Bool) (out : Slots) :=
  restored f site.left (if left then site.rightYes else site.rightNo) out

private def yes (site : Parallel.Site) (left : Bool) := if left then site.both else site.rightOnly
private def no (site : Parallel.Site) (left : Bool) := if left then site.leftOnly else site.neither

private theorem merged (f : Frame) (site : Parallel.Site) (left right : Bool) (xs ys : Slots) :
    restored (between f site left xs) site.right (if right then yes site left else no site left) ys =
      resumed f site left right xs ys := by
  simp only [restored,between,resumed,parked,ParallelReturn.joined_slots]
  cases left <;> cases right <;> rfl

theorem parts {f : Frame} (gate : Parallel.site f.proc f.pc = .ok site)
    (run : exec p policy fuel {f with pc := site.leftPC} stack m = .ok (.returned ok slots,z)) :
    ∃ lp rp l r ls rs m₁ m₂ i j k,
      findProc p site.left.name = .ok lp ∧ findProc p site.right.name = .ok rp ∧ i+j+k+2 = fuel ∧
      exec p policy i (frame lp (gather f.slots site.left)) [] m = .ok (.returned l ls,m₁) ∧
      exec p policy j (frame rp (gather f.slots site.right)) [] m₁ = .ok (.returned r rs,m₂) ∧
      exec p policy k (resumed f site l r ls rs) stack m₂ = .ok (.returned ok slots,z) := by
  obtain ⟨_,_,⟨_,left⟩,⟨types,rYes,rNo⟩⟩ := ParallelReturn.site_calls _ _ _ gate
  obtain ⟨lp,i,rest,l,ls,m₁,lf,len,L,more⟩ :=
    invocation (f := {f with pc := site.leftPC}) (arm := site.left) left run
  change exec p policy rest (between f site l ls) stack m₁ = _ at more
  have right : (between f site l ls).proc.code[(between f site l ls).pc]? =
      some (.step (.call site.right.name types site.right.slots []) (yes site l) (no site l)) := by
    cases l <;> assumption
  obtain ⟨rp,j,k,r,rs,m₂,rf,len',R,done⟩ := invocation (arm := site.right) right more
  have give : gather (between f site l ls).slots site.right = gather f.slots site.right := gather_right site f.slots ls
  rw [give] at R
  rw [merged] at done
  exact ⟨lp,rp,l,r,ls,rs,m₁,m₂,i,j,k,lf,rf,by omega,L,R,done⟩

end ViveProofs.Concurrency.Serial
