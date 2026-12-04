-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Across

/-! A transparent call and its return expose the entire nested local
    activation. Only the call instruction advances the enclosing
    procedure's local step count. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace Nested.Across
variable {σ : Type} {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {calls : Contract σ}
  {ks : Saved} {w : World σ} {f : Machine.Frame} {c : Computation α} {focus : SmallStep.Focus (World σ) (MachineState σ)}

theorem enter (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (known : ∀ {stop z}, Invoked p oracle calls name values w stop z ↔
      Activated p policy oracle calls (Machine.frame q values) w.1 w.2 stop z.1 z.2)
    (signal : focus.location (.next f [] w.1,w.2) ↔ ∃ i,
      SmallStep.Detects (activation p policy oracle calls) focus.location i (.next (Machine.frame q values) [] w.1,w.2))
    (h : Across (activation p policy oracle calls) meaning permit focus (saved f args parents yes no :: ks) c a
      (.next (Machine.frame q values) [] w.1,w.2) post (cost-count ks 1)) :
    Across (activation p policy oracle calls) meaning permit focus ks c a (.next f [] w.1,w.2) post cost := by
  let m := activation p policy oracle calls
  let k := saved f args parents yes no
  let begin_ := (Machine.Next.next f [] w.1,w.2)
  let start := (Machine.Next.next (Machine.frame q values) [] w.1,w.2)
  have return_ {n y} (r : route m (k::ks) n start y) : route m ks (count ks 1+n) begin_ y := by
    obtain ⟨out,z,i,path,tail⟩ := r
    have call := (known (z := z)).mpr ⟨i,path⟩
    exact prepend (i := 1) (.cons (call.step site prep) .nil) tail
  refine ⟨?_,h.pending,?_,?_⟩
  · intro i e
    let capture := h.visible i e
    constructor
    · intro mark
      obtain ⟨n,r⟩ := capture.forward mark
      rcases r with ⟨_,j,seen⟩|⟨out,z,i,path,tail⟩
      · exact ⟨_,survey.local_ (SmallStep.Detects.here (signal.mpr ⟨j,seen⟩))⟩
      · have call := (known (z := z)).mpr ⟨i,path⟩
        exact ⟨_,survey.prior (i := 1) (.cons (call.step site prep) .nil) tail⟩
    · intro n r
      rcases survey.split (x := begin_) (fun h => h) r with hit|⟨y,j,step,rest,count_⟩
      · rcases capture.backward (n := 0) (.inl ⟨rfl,signal.mp hit⟩) with yes|⟨_,_,_,_,_,_,_,_,v,eq,_⟩
        · exact .inl yes
        · have := SmallStep.Detects.positive v
          omega
      obtain ⟨_,out,world,seen,rfl⟩ := invoked site prep step
      obtain ⟨i,path⟩ := known.mp seen
      rcases capture.backward (n := j) (.inr ⟨out,world,i,path,rest⟩) with here|⟨v,t,d,l,b,run,ex,pre,suf,size,min⟩
      · exact .inl here
      · exact .inr ⟨v,t,d,_,b,run,ex,return_ pre,suf,by omega,by omega⟩
  · intro log v world run trace
    obtain ⟨n,y,r,out,min⟩ := h.forward run trace
    exact ⟨_,_,return_ r,out,by omega⟩
  · intro n z route_ stop
    obtain ⟨y,j,step,rest,count_⟩ := first (x := begin_) (fun e => e) route_ stop
    obtain ⟨_,out,world,seen,rfl⟩ := invoked site prep step
    obtain ⟨i,path⟩ := known.mp seen
    have nested : route m (k::ks) j start z := ⟨out,world,i,path,rest⟩
    obtain ⟨v,log,world,t,u,s,run,tr,post,h',r,size,le⟩ := h.backward nested stop
    exact ⟨v,log,world,_,u,s,run,tr,post,return_ h',r,by omega,by omega⟩

theorem resume {probe : SmallStep.Probe σ} (h : Across (activation p policy oracle calls) meaning permit probe.focus ks c a (answerTo k out w) post cost) :
    Across (activation p policy oracle calls) meaning permit probe.focus (k::ks) c a (.stop out w.1,w.2) post cost where
  visible := fun i e => {
    forward := fun v => by
      obtain ⟨n,x⟩ := (h.visible i e).forward v
      exact ⟨n,survey.resume.mpr x⟩
    backward := fun v => by
      rcases (h.visible i e).backward (survey.resume.mp v) with hit|⟨r,z,y,l,j,ran,ex,path,last,len,min⟩
      · exact .inl hit
      · exact .inr ⟨r,z,y,l,j,ran,ex,leave.mpr path,last,len,min⟩
  }
  pending := h.pending
  forward := by
    intro log v world run trace
    obtain ⟨n,y,r,out,min⟩ := h.forward run trace
    exact ⟨_,_,leave.mpr r,out,min⟩
  backward := by
    intro n z path stop
    obtain ⟨v,log,world,t,u,s,run,tr,post,h',r,size,le⟩ := h.backward (leave.mp path) stop
    exact ⟨v,log,world,t,u,s,run,tr,post,leave.mpr h',r,size,le⟩

end Nested.Across

end Vive.Compiler.Correspondence.Lexical
