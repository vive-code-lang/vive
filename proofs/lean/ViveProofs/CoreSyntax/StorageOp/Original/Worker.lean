-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Stages
import ViveProofs.CoreSyntax.StorageOp.Bound.Reader
import Std.Data.TreeMap.Lemmas

/-! Connect the initial worker's physical instructions to the
    positions read at admission. This removes prepared-line
    hypotheses for workers in the direct profile. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open Grammar (Rules)
open Ebnf (Accepts)

theorem installed (h : Bound.Installed d q) (profile : Profile d) (plain : d.byteMap = none) :
    q.body = d.body ∧ q.priorityFields? = none := by
  obtain ⟨expanded,run,pub⟩ := h
  have first := Bound.unexpanded plain profile.values profile.stage run
  rw [first] at pub
  exact ⟨pub.fixed profile.rows.quiet,(congrArg Proc.priorityFields? pub.shape).trans profile.fields⟩

theorem initial (s : Bound.Selection o d) (profile : Profile d) (plain : d.byteMap = none) :
    s.stages.input.decl.body = d.body ∧ ∀ pc, s.stages.input.callAt pc = none := by
  obtain ⟨body,fields⟩ := installed s.source profile plain
  rw [input s.stages (body.symm ▸ profile.rows) fields]
  exact ⟨body,by simp [Check.Elaboration.Body.callAt]⟩

def Statements (g : Rules) (body : Array Line) :=
  ∀ ln ∈ body, ln.content = .text ln.words → Authored.Words ln.words → ln.literalTable = none →
    Accepts g Ebnf.StorageProc.op ln.words

theorem observed (run : Bound.Observed g o d) (profile : Profile d) (plain : d.byteMap = none)
    (flat : ExclusiveSlices.NoChildren d) : Statements g d.body := by
  obtain ⟨s,valid⟩ := run flat
  obtain ⟨body,none_⟩ := initial s profile plain
  intro ln in_ text words raw
  obtain ⟨i,idx⟩ := Array.mem_iff_getElem?.mp in_
  rw [←body] at idx
  exact valid i ln idx text words raw (none_ i)

end ViveProofs.CoreSyntax.StorageOp.Original
