-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.NestedReceipt

/-! While a generated helper is active, the pending lexical expression
    still belongs to its caller. Requests operate on the current
    frame, and the final endpoint belongs to the root activation. -/
namespace Vive.Compiler.Correspondence.Lexical
open Region
open Region.Reference (ended)
namespace Nested

structure Across (m : Steps σ) (meaning : Meaning Event δ) (permit : SmallStep.Permission) (focus : SmallStep.Focus δ (MachineState σ)) (ks : Saved) (c : Computation α)
    (world : δ) (state : MachineState σ) (post : α → δ → MachineState σ → Prop) (cost : Nat) : Prop where
  visible : ∀ (ι : Type) (e : SmallStep.Listener ι focus meaning),
    SmallStep.Captures (horizon m focus.location ks) e (.compute e.site c) world state post cost
  pending : SmallStep.Pending permit meaning c world
  forward : ∀ {log a w}, c.Run log a → Trace meaning world log w →
    ∃ n y, route m ks n state y ∧ post a w y ∧ cost ≤ n
  backward : ∀ {n z}, route m ks n state z → ended z →
    ∃ a log w i y j, c.Run log a ∧ Trace meaning world log w ∧ post a w y ∧
      route m ks i state y ∧ Walk m.step j y [] z ∧ n = i+j ∧ cost ≤ i

namespace Across
variable {m : Steps σ} {meaning : Meaning Event δ} {permit : SmallStep.Permission} {focus : SmallStep.Focus δ (MachineState σ)} {ks : Saved} {c : Computation α} {post : α → δ → MachineState σ → Prop}

theorem root (stop : m.ended = ended) : Across m meaning permit focus [] c w x post k ↔ Follows m meaning permit focus c w x post k := by
  constructor
  · intro h
    refine ⟨h.visible,h.pending,h.forward,?_⟩
    intro n tr z path done
    rw [empty tr] at path ⊢
    rw [stop] at done
    exact h.backward path done
  · intro h
    exact ⟨h.visible,h.pending,h.forward,fun path done => h.backward path (stop.symm ▸ done)⟩

theorem advance (quiet : ¬focus.location x) (active : ¬ended x) (step : m.step x [] y)
    (only : ∀ z, m.step x [] z → z = y)
    (h : Across m meaning permit focus ks c w y post (cost - count ks 1)) :
    Across m meaning permit focus ks c w x post cost where
  visible := fun i e => {
    forward := fun v => by
      obtain ⟨j,seen⟩ := (h.visible i e).forward v
      exact ⟨_,survey.prior (i := 1) (.cons step .nil) seen⟩
    backward := fun v => by
      rcases survey.split active v with mark|⟨_,_,st,tail,len⟩
      · exact (quiet mark).elim
      rw [only _ st] at tail
      rcases (h.visible i e).backward tail with hit|⟨out,z,d,a,b,run,r,path,end_,size,min⟩
      · exact .inl hit
      · exact .inr ⟨out,z,d,_,b,run,r,prepend (i := 1) (.cons step .nil) path,end_,by omega,by omega⟩
  }
  pending := h.pending
  forward := by
    intro log a world run trace
    obtain ⟨n,y,r,out,min⟩ := h.forward run trace
    exact ⟨_,_,prepend (i := 1) (.cons step .nil) r,out,by omega⟩
  backward := by
    intro n z path stop
    obtain ⟨a,k,s,r,len⟩ := first active path stop
    rw [only a s] at r
    obtain ⟨v,log,world,i,y,j,run,tr,out,start,rest,size,le⟩ := h.backward r stop
    exact ⟨v,log,world,_,y,j,run,tr,out,prepend (i := 1) (.cons step .nil) start,rest,by omega,by omega⟩

theorem ask {P : Option Packet → δ → MachineState σ → Prop} (done : m.ended = ended)
    (offer : Follows m meaning permit focus (.ask name args .done) w x P 1)
    (next : ∀ {v a y}, P v a y → Across m meaning permit focus ks (k v) a y post (cost - count ks 1)) :
    Across m meaning permit focus ks (.ask name args k) w x post cost where
  visible := fun i e => {
    forward := by
      intro h
      cases h with
      | here hit =>
        obtain ⟨_,seen⟩ := (offer.visible i e).forward (.here hit)
        exact ⟨_,survey.local_ seen⟩
      | reply ans v =>
        obtain ⟨_,_,path,out,_⟩ := offer.forward (.ask .done) (.cons (e.responds ▸ ans) .nil)
        obtain ⟨_,seen⟩ := ((next out).visible i e).forward v
        exact ⟨_,survey.prior path seen⟩
    backward := fun v => by
      rcases survey.issued (e := e) done offer v with mark|⟨x,s,y,a,b,ans,post,path,rest,size,min⟩
      · exact .inl (.here mark)
      rcases ((next post).visible i e).backward rest with hit|⟨out,z,d,j,l,run,r,tail,end_,sum,least⟩
      · exact .inl (.reply ans hit)
      · have := count_mono (ks := ks) min
        exact .inr ⟨out,z,d,_,l,.send ans run,r,prepend path tail,end_,by omega,by omega⟩
  }
  pending := by
    cases offer.pending with
    | ask possible _ =>
      apply SmallStep.Pending.ask possible
      intro _ _ reply
      obtain ⟨_,_,_,ok,_⟩ := offer.forward (.ask .done) (.cons reply .nil)
      exact (next ok).pending
  forward := by
    intro log a world run trace
    cases run with
    | ask rest =>
      cases trace with
      | cons reply tr =>
        obtain ⟨i,s,path,h,min⟩ := offer.forward (.ask .done) (.cons reply .nil)
        obtain ⟨j,y,tail,r,le⟩ := (next h).forward rest tr
        have := count_mono (ks := ks) min
        exact ⟨_,_,prepend path tail,r,by omega⟩
  backward := by
    intro n z path stop
    obtain ⟨i,y,visit,returned,after_⟩ := cut path stop
    rw [←done] at returned
    obtain ⟨v,log,w',a,state,b,events,tr,observed,start,rest,len,min⟩ := offer.backward visit returned
    have eq : log = [⟨name,args,v⟩] := by cases events with | ask e => cases e; rfl
    rw [eq] at tr
    have first : meaning ⟨name,args,v⟩ w w' := by cases tr with | cons r rest => cases rest; exact r
    obtain ⟨j,tail,l⟩ := after_ a b state rest len
    obtain ⟨out,log,world,t,u,s,run,tr,post,h,r,size,le⟩ := (next observed).backward tail stop
    have := count_mono (ks := ks) min
    exact ⟨out,_,world,_,u,s,.ask run,.cons first tr,post,prepend start h,r,by omega,by omega⟩

end Across
end Nested

end Vive.Compiler.Correspondence.Lexical
