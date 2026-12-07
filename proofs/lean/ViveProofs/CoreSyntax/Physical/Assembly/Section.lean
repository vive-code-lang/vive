-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Step

/-! A section begins at a target row. Following clobbers and
    instruction rows extend only this section. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core (Line)
open Vive.Core.Assembly (Variant)
open Vive.Core.Syntax.Assembly (add)

inductive Section : List Line → Variant → Prop
  | target (tag : line.words = "target"::name::features) (start : Target name features v) : Section [line] v
  | clobber (previous : Section rows v) (tag : line.words = "clobber"::rs) (valid : Registers rs) :
      Section (rows ++ [line]) (clobber v rs)
  | memory (previous : Section rows v) (tag : line.words = "operand"::"rm"::n::ns) (valid : InputNames (n::ns)) :
      Section (rows ++ [line]) (memory v (n::ns))
  | instruction (previous : Section rows v) (tag : line.words = ["|",s]) :
      Section (rows ++ [line]) (instruction v s)

private theorem extend (ok : rows.foldlM add prev = .ok vs) (step : Step (line : Line).words vs out) :
    (rows ++ [line]).foldlM add prev = .ok out := by
  rw [List.foldlM_append,ok]
  simp [step_iff.mpr step,bind,Except.bind,pure,Except.pure]

theorem Section.fold (s : Section rows v) (prior : List Variant) : rows.foldlM add prior = .ok (v::prior) := by
  induction s with
  | target tag start => exact extend (rows := []) rfl (tag.symm ▸ Step.target start)
  | clobber _ tag regs ih => exact extend ih (tag.symm ▸ Step.clobber regs)
  | memory _ tag ins ih => exact extend ih (tag.symm ▸ Step.memory ins)
  | instruction _ tag ih => exact extend ih (tag.symm ▸ Step.instruction)

def inputs (ln : Line) := match ln.words with | "operand"::"rm"::ns => ns | _ => []

theorem Section.memoryInputs (s : Section rows v) : v.memoryInputs = rows.flatMap inputs := by
  induction s with
  | target tag start => obtain ⟨_,_,_,_,rfl⟩ := start; simp [inputs,tag]
  | clobber _ tag _ ih => simp [Assembly.clobber,inputs,tag,ih]
  | memory _ tag _ ih => simp [Assembly.memory,inputs,tag,ih]
  | instruction _ tag ih => simp [Assembly.instruction,inputs,tag,ih]

def lines (ln : Line) := match ln.words with | ["|",s] => [s] | _ => []
def registers (ln : Line) := match ln.words with | "clobber"::rs => rs | _ => []

theorem Section.instructions (s : Section rows v) : v.instructions.toList = rows.flatMap lines := by
  induction s with
  | target tag start => obtain ⟨_,_,_,_,rfl⟩ := start; simp [lines,tag]
  | clobber _ tag _ ih => simp [Assembly.clobber,lines,tag,ih]
  | memory _ tag _ ih => simp [Assembly.memory,lines,tag,ih]
  | instruction _ tag ih => simp [Assembly.instruction,lines,tag,ih]

theorem Section.clobbers (s : Section rows v) : v.clobbers = rows.flatMap registers ∧ Registers v.clobbers := by
  induction s with
  | target tag start => obtain ⟨_,_,_,_,rfl⟩ := start; simp [registers,tag,Registers]
  | clobber _ tag valid ih =>
    refine ⟨by simp [Assembly.clobber,registers,tag,ih.1],?_⟩
    intro name mem
    rcases List.mem_append.mp mem with old | fresh
    · exact ih.2 name old
    · exact valid name fresh
  | memory _ tag _ ih => simpa [Assembly.memory,registers,tag] using ih
  | instruction _ tag ih => simpa [Assembly.instruction,registers,tag] using ih

def start? (ln : Line) := match ln.words with | "target"::name::features => some (name,features) | _ => none

theorem Section.first (s : Section rows v) :
    ∃ line tail name words, rows = line::tail ∧ line.words = "target"::name::words ∧
      Architecture name v.arch ∧ Types.Each (Requirement v.arch) words v.features ∧ tail.filterMap start? = [] := by
  induction s with
  | target tag start =>
    obtain ⟨_,_,a,f,rfl⟩ := start
    exact ⟨_,[],_,_,rfl,tag,a,f,rfl⟩
  | clobber _ tag _ ih | memory _ tag _ ih | instruction _ tag ih =>
    obtain ⟨hd,tail,_,_,rfl,first,a,f,empty⟩ := ih
    exact ⟨hd,_,_,_,rfl,first,a,f,by simp [empty,start?,tag]⟩

end ViveProofs.CoreSyntax.Physical.Assembly
