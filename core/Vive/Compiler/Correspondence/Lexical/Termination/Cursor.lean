-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Closure
import Vive.Compiler.Correspondence.Lexical.Termination.Operands

/-! Continuing a counted loop consumes one unit of its saved cursor's
    remaining unsigned range. The nested body restores the cursor.
    A checked successor that exceeds the range takes the refusal exit. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
def Continues (body : Action) (s : Scope) (log : List Event) (out : Scope) :=
  body s log (.inl out) ∨ body s log (.inr (.again out))

theorem entered {test : Scalar} {body : Action} (step : iteration test body x trace (.inl y)) :
    ∃ l r, (test.eval x).Run l (some 1) ∧ Continues body x r y := by
  obtain ⟨z,_,_,⟨branch,l,r,t,chosen,_⟩,⟨_,eq⟩,_⟩ := step
  rcases (Computation.run_handle ..).mp t with ⟨_|b,run,rfl⟩|⟨_,_,rfl⟩
  · obtain ⟨_,rfl⟩ := chosen; cases eq
  · by_cases yes : b = 1
    · subst b
      have used : body x r z := chosen
      refine ⟨l,r,run,?_⟩
      rcases z with _|(_|_|_) <;> cases eq
      · exact .inl used
      · exact .inr used
    · simp only [decideBranch,yes,if_false] at chosen
      obtain ⟨_,rfl⟩ := chosen; cases eq
  · obtain ⟨_,rfl⟩ := chosen; cases eq

theorem increased {v : UInt64} (ok : operation false "+" x 1 = some v) : v.toNat = x.toNat+1 := by
  simp [operation,Word.applyWord,Word.arithmetic,Arithmetic.fits,Arithmetic.exactValue] at ok
  obtain ⟨fits,rfl⟩ := ok
  simpa using Nat.mod_eq_of_lt fits

private theorem increment (ok : (Count.increment.eval s).Run log (some v)) :
    ∃ x, getWord s .cursor = some x ∧ v.toNat = x.toNat+1 := by
  obtain ⟨_,run⟩ := packet ok
  obtain ⟨x,y,hit,advance,eq⟩ := affine (e := Count.increment) rfl rfl rfl run
  cases (List.cons.inj eq).1
  exact ⟨x,by rw [getWord,hit]; rfl,increased advance⟩

private def distance (s : Scope) := 2^64 - ((getWord (frame s) .cursor).getD 0).toNat

private theorem moved (ok : (Count.advance name s).Run log (.inl t)) : distance t < distance s := by
  rcases (Computation.run_handle ..).mp ok with ⟨_|v,run,eq⟩|⟨_,_,eq⟩ <;> try contradiction
  cases eq
  obtain ⟨x,found,h⟩ := increment run
  have before : getWord (frame s) .cursor = some x := by rw [getWord,lookup_frame]; exact found
  have exists_ : ∃ packet, (frame s).lookup Binding.cursor = some packet := by
    cases h : (frame s).lookup Binding.cursor
    · simp [getWord,h] at before
    · exact ⟨_,rfl⟩
  obtain ⟨_,hit⟩ := exists_
  have after_ : getWord (frame ((s.assign (.named name) [v]).assign .cursor [v])) .cursor = some v := by
    rw [frame_cursor,frame_named,getWord,known hit]; rfl
  unfold distance
  rw [after_,before]
  simp only [Option.getD_some]
  have bound := x.toNat_lt
  omega

private theorem bump (body : Stable r) (go : Continues (Count.pass name r) x tr y) : distance y < distance x := by
  have keep : Keeps (fun s => s = frame x) (r.seq (.pure Count.finish)) := @Keeps.finish _ r (@body (fun s => s = frame x))
  rcases go with ⟨state,_,_,lhs,rhs,_⟩|⟨state,_,_,lhs,rhs,_⟩
  · cases state with
    | inr _ => obtain ⟨_,eq⟩ := rhs; cases eq
    | inl u =>
      have same : frame u = frame x := keep rfl lhs
      have lt := moved rhs
      simpa only [distance,same] using lt
  · cases state with
    | inl u =>
      rcases (Computation.run_handle ..).mp rhs with ⟨_|_,_,eq⟩|⟨_,_,eq⟩ <;> cases eq
    | inr _ =>
      obtain ⟨_,eq⟩ := rhs
      cases eq
      obtain ⟨z,_,_,_,⟨_,e⟩,_⟩ := lhs
      rcases z with _|(_|_|_) <;> cases e

theorem counted (name : String) (body : Block) : Descent (iteration Count.condition (Count.pass name body.run)) := by
  apply Descent.rank distance
  intro x log y step
  obtain ⟨_,_,_,go⟩ := entered step
  exact bump (stable body) go

end Termination

end Vive.Compiler.Correspondence.Lexical
