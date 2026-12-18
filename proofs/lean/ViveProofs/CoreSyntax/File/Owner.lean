-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Source

/-! An ordinary physical module retains the supplied source label.
    Nominal substitutions and closing a block keep the same owner. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Header (bind_iff)

private theorem opening_file (read : (s : Blocks.State).header types line capture = .ok t) : t.result.file = s.result.file := by
  unfold Blocks.State.header at read
  dsimp only at read
  cases capture <;> split at read <;> (try obtain ⟨_,_,read⟩ := bind_iff.mp read) <;> cases read <;> rfl

private theorem closing_file (read : Blocks.finishBlock m d = .ok unit) : unit.file = m.file := by
  unfold Blocks.finishBlock at read
  split at read
  · obtain ⟨_,_,read⟩ := bind_iff.mp read
    cases read; rfl
  · cases read; rfl

private theorem add_file (ok : (s : Blocks.State).add types ln capture = .ok t) :
    t.result.file = s.result.file := by
  unfold Blocks.State.add at ok
  by_cases empty : ln.words.isEmpty <;> simp only [empty,if_true,if_false,Bool.false_eq_true,pure_bind,bind_pure] at ok
  · cases ok; rfl
  split at ok
  · split at ok
    · split at ok
      · simp [Line.problem,bind,Except.bind] at ok
      obtain ⟨_,last,done⟩ := bind_iff.mp ok
      cases done
      exact closing_file last
    · cases ok; rfl
  · exact opening_file ok

private theorem step_file (ok : Block ctx r s t) : t.result.file = s.result.file := by
  obtain ⟨b,run,rfl⟩ := ((issueRow_iff s).mp ok).2
  have keep : (b.dedent r).result.file = b.result.file := by
    unfold Blocks.State.dedent
    split <;> first | rfl | (split <;> rfl)
  rw [keep]
  unfold Bodies.Context.bindOperands Bodies.Context.issuedOperands at run
  split at run
  · split at run
    · exact add_file run
    · exact add_file (bind_iff.mp run).choose_spec.2
  · exact add_file (bind_iff.mp run).choose_spec.2

private theorem rows_file (h : Read (Block ctx) rows s t) : t.result.file = s.result.file := by
  induction h with
  | done => rfl
  | more a _ ih => exact ih.trans (step_file a)

theorem parseCore_path (cond : direct text) (cache : Original prep) (read : parseCore text file imports prep = .ok m) :
    m.file = file := by
  obtain ⟨_,_,doc⟩ := Document.exists text
  obtain ⟨_,_,steps,_,rfl⟩ := (parseCore_plain cond cache doc).mp read
  exact rows_file steps

end ViveProofs.CoreSyntax.File

