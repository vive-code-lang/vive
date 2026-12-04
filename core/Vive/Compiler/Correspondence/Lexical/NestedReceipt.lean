-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.NestedSight
import Vive.Compiler.Correspondence.Lexical.Follows

/-! An observation may occur at the current query or later in its
    caller. In the latter case recover the query response and a
    residual path beginning immediately after that response. -/
namespace Vive.Compiler.Correspondence.Lexical
open Region Region.Reference
open SmallStep (Listener Notices)
namespace Nested
variable {m : Steps σ} {meaning : Meaning Event δ} {focus : SmallStep.Focus δ (MachineState σ)}
    {e : Listener ι focus meaning} {P : Option Packet → δ → MachineState σ → Prop}

theorem survey.issued (done : m.ended = ended)
    (offer : Follows m meaning permit focus (.ask name args .done) w x P 1)
    (hit : survey m focus.location ks n x) :
    e.marks e.site name args w ∨ ∃ v s y a b, e.supply e.site ⟨name,args,v⟩ w s ∧ P v s y ∧
      SmallStep.Route m a x y ∧ survey m focus.location ks b y ∧ n = count ks a+b ∧ 1 ≤ a := by
  rcases survey.divide hit with ⟨i,vis,k⟩|⟨i,z,path,stop,k⟩
  · rcases (offer.visible _ e).backward vis with here|⟨v,s,y,a,b,r,post,path,seen,eq,min⟩
    · cases here with
      | here h => exact .inl h
      | reply _ bad => cases bad
    · obtain ⟨l,rest,size⟩ := k a b y seen eq
      cases r with
      | send r tail =>
        cases tail
        exact .inr ⟨_,_,_,_,_,r,post,path,rest,size,min⟩
  · rw [←done] at stop
    obtain ⟨v,log,s,a,y,b,run,tr,post,pref,suffix,len,min⟩ := offer.backward path stop
    obtain ⟨l,rest,size⟩ := k a b y suffix len
    have eq : log = [⟨name,args,v⟩] := by cases run with | ask r => cases r; rfl
    rw [eq] at tr
    have ans : meaning ⟨name,args,v⟩ w s := by cases tr with | cons r t => cases t; exact r
    exact .inr ⟨v,s,y,a,l,e.responds.symm ▸ ans,post,pref,rest,size,min⟩

end Nested

end Vive.Compiler.Correspondence.Lexical
