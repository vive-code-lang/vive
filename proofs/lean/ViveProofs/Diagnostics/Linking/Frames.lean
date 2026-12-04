-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Fault
import Vive.Compiler.Correspondence.Link

/-! The linking certificate couples the complete current and suspended activation stacks. -/
namespace ViveProofs.Diagnostics.Linking
open Vive.Core

open Reference Reference.Machine
open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Link (Certificate Frames Saves)

variable {p q : Checked} {rename : Link.Renaming} {names : List String}

/-- The linked activation has the same PC and slot state. -/
theorem active (cur : Frames rename names f g mode) :
    g.proc.decl.name = rename f.proc.decl.name ∧ g.pc = f.pc ∧ g.slots = f.slots := by
  cases cur with
  | here h => exact ⟨h.1,rfl,rfl⟩

theorem begin (cert : Certificate p q rename root mode)
    (before : p.findProc? root = some a) (after : q.findProc? (rename root) = some b) (args : Slots) :
    Frames rename cert.names (frame a args) (frame b args) mode := by
  obtain ⟨_,_,left,right,h⟩ := cert.valid.pair cert.contains
  cases Option.some.inj (before.symm.trans left)
  cases Option.some.inj (after.symm.trans right)
  unfold frame
  rw [Link.entrySlots_eq h.2.2.2.1]
  exact .here h

/-- Every provider prefix has a prefix of the renamed program
    with synchronized active and suspended frames. -/
theorem reached (valid : Link.Valid p q rename names mode)
    (entry : Frames rename names (frame a args) (frame b args) mode)
    (run : Provider.Prefix p policy oracle a args init start f ks mem after) :
    ∃ g ls, Provider.Prefix q policy oracle b args init start g ls mem after ∧
      Frames rename names f g mode ∧ Saves rename names ks ls mode := by
  induction run with
  | begin => exact ⟨_,_,.begin,entry,.empty⟩
  | next _ step ih =>
    obtain ⟨_,_,prior,cur,stack⟩ := ih
    obtain ⟨_,other,pair⟩ := Link.provider_step valid cur stack step
    cases pair with
    | next current saved => exact ⟨_,_,.next prior other,current,saved⟩

theorem reached_back (valid : Link.Valid p q rename names mode)
    (entry : Frames rename names (frame a args) (frame b args) mode)
    (run : Provider.Prefix q policy oracle b args init start g ls mem after) :
    ∃ f ks, Provider.Prefix p policy oracle a args init start f ks mem after ∧
      Frames rename names f g mode ∧ Saves rename names ks ls mode := by
  induction run with
  | begin => exact ⟨_,_,.begin,entry,.empty⟩
  | next _ step ih =>
    obtain ⟨_,_,prior,cur,stack⟩ := ih
    obtain ⟨_,other,pair⟩ := Link.provider_back valid cur stack step
    cases pair with
    | next current saved => exact ⟨_,_,.next prior other,current,saved⟩

private theorem known (cert : Certificate p q rename root mode) (entry : p.findProc? root = some a)
    (chain : Provider.SavedPath p policy grant a initial proc args stack) :
    proc.decl.name ∈ cert.names ∧ p.findProc? proc.decl.name = some proc := by
  induction chain with
  | root => rw [proc_name entry]; exact ⟨cert.contains,entry⟩
  | push _ _ instr _ found _ ih =>
    obtain ⟨_,_,src,_,aligned⟩ := cert.valid.pair ih.1
    cases Option.some.inj (src.symm.trans ih.2)
    rw [←Checked.findProc?_eq] at found
    rw [proc_name found]
    exact ⟨aligned.called instr,found⟩

theorem coveredFrame (cert : Certificate p q rename root mode) (entry : p.findProc? root = some a)
    (run : Provider.Prefix p policy oracle a args initial start f ks m host) : f.proc.decl.name ∈ cert.names := by
  have supply : Provider.Supplies p oracle (fun _ _ _ _ => True) := by simp [Provider.Supplies]
  obtain ⟨_,chain,_⟩ := run.current supply
  exact (known cert entry chain).1

end ViveProofs.Diagnostics.Linking
