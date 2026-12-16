-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration
import ViveProofs.CoreSyntax.Policy.Transport.Invocation

/-! Successful line preparation extends the existing stream. A
    call, whether structured or given in source words, adds its
    own selected application after that stream. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check Elaboration
open Vive.Source (Invocation)

inductive Direct (ln : Line) : Prop where
  | text (read : ln.content = .text ("call" :: name :: args))
  | call (read : ln.content = .invoke inv)

theorem Direct.head (src : Direct ln) : ln.words.head? = some "call" := by
  cases src <;> simp [Line.words, *,Vive.Source.Instruction.words]

theorem Direct.enabled (src : Direct ln) (hit : ln ∈ d.body) : needsPreparation d names := by
  unfold needsPreparation
  rw [Bool.or_eq_true]
  right
  apply Array.any_eq_true.mpr
  obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hit
  exact ⟨i,h,by simp [src.head]⟩

theorem Direct.active (src : Direct ln) : ln.content.call? ≠ .ok none := by
  intro h
  cases src with
  | call eq => rw [eq] at h; cases Except.ok.inj h
  | text eq =>
    rw [eq,Vive.Source.Instruction.call?] at h
    obtain ⟨_,_,bad⟩ := Result.bind_ok h
    cases Except.ok.inj bad

def Chosen (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc) (ln : Line) (atCall : Line → Op → Prop) :=
  ∃ inv, ln.content.call? = .ok (some inv) ∧
    ∃ c : Choice p scope methods d ln inv, atCall (annotated c.decl ln) c.op

theorem line {frames : Frames visible d} (ok : prepareLine p scope methods d visible names b pc site frames = .ok out) :
    Extends (stream b) (stream out) ∧
      (Direct site → Chosen p scope methods d site (Issued (stream b) (stream out))) := by
  unfold prepareLine at ok
  obtain ⟨inv,read,ok⟩ := Result.bind_ok ok
  cases inv with
  | some v =>
    simp only [bind_pure] at ok
    obtain ⟨c,h⟩ := invocation_as rfl read ok
    exact ⟨h.1,fun _ => ⟨v,read,c,h⟩⟩
  | none =>
    refine ⟨?_,fun call_ => (call_.active read).elim⟩
    simp only [pure_bind] at ok
    obtain ⟨⟨builder,src⟩,entries,ok⟩ := Result.bind_ok ok
    have same : stream builder = stream b := by
      apply Result.forIn_inv entries (fun v => stream v.1 = stream b) rfl
      rintro i _ ⟨prior,l⟩ next base got
      obtain ⟨⟨filled,t⟩,used,got⟩ := Result.bind_ok got
      cases Except.ok.inj got
      exact (literal used).trans base
    obtain ⟨⟨places,row⟩,_,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    rw [←same]
    exact Extends.line (Builder.entryLoans {builder with toBuilder := places} d) row

end ViveProofs.CoreSyntax.Policy.Transport
