-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Scope

/-! Every finite structured block restores its enclosing bindings.
    A counted loop owns the first cursor and limit in its scope.
    Both disappear on exit, exposing the enclosing pair unchanged. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
private def Returned (P : Scope → Prop) : Flow → Prop
  | .inl x => P (frame x)
  | .inr (.answer _) => True
  | _ => False

private theorem Returned.preserves (h : Returned P v) : Preserves P v := by rcases v with _|(_|_|_) <;> first | exact h | contradiction

private theorem iter (body : Keeps P a) (before : P (frame x)) (step : iteration e a x log y) :
    Sum.elim (fun x => P (frame x)) (Returned P) y := by
  obtain ⟨z,_,_,s,⟨_,rfl⟩,_⟩ := step
  have leave : Keeps P (.pure fun u => .inr (.leave u)) := by rintro _ _ _ h ⟨_,rfl⟩; exact h
  have ok := (body.select leave) before s
  rcases z with _|(_|_|_) <;> exact ok

private theorem repeats (body : Keeps P a) (before : P (frame x)) (run : Region.Repeat (iteration e a) x log out) : Returned P out := by
  induction run with
  | stop step => exact iter body before step
  | more step _ ih => exact ih (iter body before step)

theorem Keeps.loop {e : Scalar} (h : Keeps P a) : Keeps P (.Repeat (iteration e a)) :=
  fun before run => (repeats h before run).preserves

private def localScope (P : Scope → Prop) (key : String) (vars : Scope) :=
  ∃ i b s, vars = (.named key,[])::(.cursor,i)::(.limit,b)::s ∧ P s

private theorem setup (h : P (frame s)) (run : (Count.setup name expr s).Run log z) : Returned (localScope P name) z := by
  rcases (Computation.run_handle ..).mp run with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
  · cases v
    · exact True.intro
    · exact ⟨_,_,_,rfl,h⟩
  · exact True.intro

private theorem advance : Keeps (localScope P name) (Computation.action (Count.advance name)) := by
  rintro s log z ⟨i,b,outer,eq,h⟩ run
  rcases (Computation.run_handle ..).mp run with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
  · cases v with
    | none => exact True.intro
    | some value =>
      change localScope P name (frame ((s.assign (.named name) [value]).assign .cursor [value]))
      rw [frame_cursor,frame_named,eq]
      exact ⟨[value],b,outer,by simp [Scope.assign],h⟩
  · exact True.intro

theorem Keeps.finish (h : Keeps P r) : Keeps P (r.seq (.pure Count.finish)) := by
  rintro _ _ _ hs ⟨z,_,_,lhs,⟨_,rfl⟩,_⟩
  have post := h hs lhs
  rcases z with _|(_|_|_) <;> exact post

theorem Keeps.count (body : Stable a) (rest : Keeps P b) : Keeps P (Count.run name expr a b) := by
  rintro s log out before ⟨start,_,_,enter,next,_⟩
  have opened := setup before enter
  rcases start with u|(_|_|_) <;> try contradiction
  · obtain ⟨last,_,_,steps,end_,_⟩ := next
    have pass : Keeps (localScope P name) (Count.pass name a) := Keeps.after (Keeps.finish (body _)) advance
    have stable := repeats pass opened steps
    rcases last with v|(_|_|_) <;> try contradiction
    · obtain ⟨i,l,outer,seq,h⟩ := stable
      obtain ⟨_,_,_,⟨_,rfl⟩,run,_⟩ := end_
      apply rest _ run
      rw [Count.exitScope,frame_drop,seq]
      exact h
    · obtain ⟨_,rfl⟩ := end_; exact True.intro
  · obtain ⟨_,rfl⟩ := next; exact True.intro

theorem stable (block : Block) : Stable block.run := by
  induction block <;> intro P
  case done => rintro _ _ _ h ⟨_,rfl⟩; exact h
  case declare ih => exact Keeps.declare ih
  case assign ih => exact Keeps.assign.after (ih P)
  case effect ih => exact Keeps.effect.after (ih P)
  case inspect cases_ rest => exact Keeps.after (Keeps.inspect cases_) (rest P)
  case branch y n b => exact Keeps.after (Keeps.select (y P) (n P)) (b P)
  case loop body rest => exact Keeps.after (Keeps.loop (body P)) (rest P)
  case count body rest => exact Keeps.count body (rest P)
  case transfer again =>
    rintro _ _ _ h ⟨_,rfl⟩
    cases again <;> exact h
  case labels => rintro _ _ _ _ ⟨_,_,_,_,⟨_,rfl⟩,_⟩; exact True.intro
  case ret =>
    intro x tr y _ run
    rcases (Computation.run_handle ..).mp run with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact True.intro

end Termination

end Vive.Compiler.Correspondence.Lexical
