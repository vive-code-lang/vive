-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Focus

/-! If a request occurs beyond the current statement, its complete
    response trace reaches the next statement. A recurrent phase
    consumes at least one physical instruction before restarting. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
def Carries (m : Region.Machine Empty σ) (supply : Responses ι ω) (c : Code ι α) (w : ω) (x : σ) (post : Rel α ω σ) :=
  ∀ {v z}, Run supply c w v z → ∃ n y, Route m n x y ∧ post v z y

namespace Sees
variable {ι α β σ ω : Type} {m : Region.Machine Empty σ} {focus : Focus ω σ} {reply : Region.Meaning Event ω} {e : Listener ι focus reply}
  {pre : Rel α ω σ} {post : Rel β ω σ}

theorem seq {q : Code ι α} {next : α → Code ι β} (a : Sees m e q s x pre i) (ok : Carries m e.supply q s x pre)
    (b : ∀ {v w y}, pre v w y → Sees m e (next v) w y post j) :
    Sees m e (.seq q next) s x post (i+j) where
  forward := by
    intro seek
    rcases Notices.seq.mp seek with here|⟨v,w,run,there⟩
    · exact a.forward here
    · obtain ⟨n,_,path,initial⟩ := ok run
      obtain ⟨l,rest⟩ := (b initial).forward there
      exact ⟨n+l,Detects.after path rest⟩
  backward := by
    intro _ hit
    rcases a.backward hit with here|⟨v,w,y,k,l,run,out,path,seen,bound,low⟩
    · exact .inl (.first here)
    rcases (b out).backward seen with there|⟨t,r,z,k',l',val,in_,tail,end_,size,min⟩
    · exact .inl (.next run there)
    · exact .inr ⟨t,r,z,k+k',l',.seq run val,in_,Region.Walk.append path tail,end_,by omega,by omega⟩

section Loop
variable {body : α → Code ι (α ⊕ β)}
    (part : ∀ {a s x}, pre a s x → Sees m e (body a) s x (Sum.elim pre post) 1)
    (move : ∀ {a s x}, pre a s x → Carries m e.supply (body a) s x (Sum.elim pre post))

include part move in
private theorem forward_loop {a s x} (input : pre a s x) (hit : Notices e.supply e.marks (.loop body a) s) :
    ∃ n, Detects m focus.location n x := by
  generalize eq : Code.loop body a = item at hit
  induction hit generalizing a x <;> cases eq
  case body h _ => exact (part input).forward h
  case again rest ih done =>
    obtain ⟨i,_,path,start⟩ := move input done
    obtain ⟨j,seen⟩ := ih part move start rfl
    exact ⟨i+j,Detects.after path seen⟩

include part in
private theorem backward_loop {a s x n} (input : pre a s x) (hit : Detects m focus.location n x) :
    Notices e.supply e.marks (.loop body a) s ∨ Passed (localPath m focus.location) e.supply (.loop body a) s x post 0 n := by
  induction n using Nat.strongRecOn generalizing a s x with
  | ind n ih =>
    rcases (part input).backward hit with here|⟨v,w,y,i,j,run,in_,path,end_,count,min⟩
    · exact .inl (.body here)
    cases v with
    | inr out => exact .inr ⟨out,w,y,i,j,.stop run,in_,path,end_,count,Nat.zero_le _⟩
    | inl b =>
      rcases ih j (by omega) in_ end_ with here|⟨out,z,q,i',j',done,valid,more,rest,size,_⟩
      · exact .inl (.again run here)
      · exact .inr ⟨out,z,q,i+i',j',.more run done,valid,Region.Walk.append path more,rest,by omega,Nat.zero_le _⟩

include part move in
theorem loop (input : pre a s x) : Sees m e (.loop body a) s x post 0 :=
  ⟨forward_loop part move input,fun h => backward_loop part input h⟩

end Loop
end Sees

end SmallStep

end Vive.Compiler.Correspondence.Lexical
