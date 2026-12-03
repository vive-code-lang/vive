-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Across

/-! A transparent call and its return expose the entire nested local
    activation. Only the call instruction advances the enclosing
    procedure's local step count. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace Nested.Across
variable {σ : Type} {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {calls : Contract σ}
  {ks : Saved} {w : World σ} {f : Machine.Frame} {c : Computation α}

theorem enter (site : f.proc.code[f.pc]? = some (.step (.call name types args windows) yes no))
    (prep : prepareCall f.slots args windows = .ok (some (values,parents)))
    (known : ∀ {stop z}, Invoked p oracle calls name values w stop z ↔
      Activated p policy oracle calls (Machine.frame q values) w.1 w.2 stop z.1 z.2)
    (h : Across (activation p policy oracle calls) meaning permit (saved f args parents yes no :: ks) c a
      (.next (Machine.frame q values) [] w.1,w.2) post (cost-count ks 1)) :
    Across (activation p policy oracle calls) meaning permit ks c a (.next f [] w.1,w.2) post cost := by
  let m := activation p policy oracle calls
  let k := saved f args parents yes no
  let begin_ := (Machine.Next.next f [] w.1,w.2)
  let start := (Machine.Next.next (Machine.frame q values) [] w.1,w.2)
  have return_ {n y} (r : route m (k::ks) n start y) : route m ks (count ks 1+n) begin_ y := by
    obtain ⟨out,z,i,path,tail⟩ := r
    have call := (known (z := z)).mpr ⟨i,path⟩
    exact prepend (i := 1) (.cons (call.step site prep) .nil) tail
  refine ⟨h.pending,?_,?_⟩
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

theorem resume (h : Across (activation p policy oracle calls) meaning permit ks c a (answerTo k out w) post cost) :
    Across (activation p policy oracle calls) meaning permit (k::ks) c a (.stop out w.1,w.2) post cost where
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
