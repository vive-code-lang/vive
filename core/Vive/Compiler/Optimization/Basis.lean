-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sound
import Vive.Compiler.Optimization.Graph
import Vive.Core.Optimize.Elision.Provider

/-! An optimization can use only facts discovered from actual writes
and call retention. In that case it needs the widths of entered
frames, independently of the values supplied by a provider. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine FrameOccupancy Correspondence.Frame
variable {source : Scope} {p q : Checked} {name : String} {a b : CheckedProc}
  {args : Slots} {policy : RunPolicy} {oracle : Provider.Oracle σ} {mem : Memory} {host : σ}

private def fits (p : Checked) : Instr → Bool
  | .step (.call name _ xs _) .. => (p.findProc? name).all (·.decl.args.length == xs.length)
  | _ => true

abbrev Widths (p : Checked) := p.procs.all fun q => q.code.all (fits p)

private theorem width (valid : Widths p) (arrived : Provider.Arrival p policy grant a initial proc start)
    (root : a ∈ p.procs) (size : initial.size = a.decl.slots.length) : start.size = proc.decl.slots.length := by
  cases arrived with
  | root => exact size
  | called outer _ _ site prep found =>
    obtain ⟨bound,code⟩ := Array.getElem?_eq_some_iff.mp site
    have checked := Array.all_eq_true.mp (List.all_eq_true.mp valid _ (outer.member root)) _ bound
    simp [code,fits,Checked.findProc?_eq,found] at checked
    simp [entrySlots,Proc.slots,prepare_size prep,checked]

inductive Basis (source : Scope) (p : Checked) (root : String) where
  | frames (use : source.mode ≠ .unrestricted) (proof : Composition.Certificate source.program p root true)
  | widths (use : source.mode = .unrestricted) (sizes : Widths p)

private theorem typedHistory {mode : Assumptions} (use : mode ≠ .unrestricted) (path : Provider.History p policy (mode.grant p) proc start pc s) :
    Provider.History p policy (Composition.Supply p.records) proc start pc s := by
  induction path with
  | entry => exact .entry
  | jump _ site prior => exact .jump prior site
  | op _ site raw prior => exact .op prior site raw
  | denied _ site permitted prior => exact .denied prior site permitted
  | scheduled _ site obs prior => exact .scheduled prior site obs
  | windowRefused _ site prepared prior => exact .windowRefused prior site prepared
  | call _ site prep found _ ret prior child => exact .call prior site prep found child ret
  | native _ site prep found leaf grant prior => exact .native prior site prep found leaf (Assumptions.typed use grant)

private theorem typedPath {mode : Assumptions} (use : mode ≠ .unrestricted) (saved : Provider.SavedPath p policy (mode.grant p) a args proc start ks) :
    Provider.SavedPath p policy (Composition.Supply p.records) a args proc start ks := by
  induction saved with
  | root => exact .root
  | push _ path site prep found internal prior => exact .push prior (typedHistory use path) site prep found internal

variable (base : Basis source p name) (left : p.findProc? name = some a)
  (inputs : Composition.Inputs p.records a.decl args)

include base left inputs

theorem Basis.arity
    (saved : Provider.SavedPath p policy (source.mode.grant p) a (entrySlots a args) proc start ks) :
    start.size = proc.decl.slots.length := by
  have size : (entrySlots a args).size = a.decl.slots.length := by simp [entrySlots,Proc.slots,inputs.arity]
  cases base with
  | widths _ sizes =>
    have root := List.mem_of_find?_eq_some (by simpa only [Checked.findProc?_eq] using left)
    have origin := Provider.Arrival.root.saved saved
    exact width sizes origin root size
  | frames use frames =>
    cases saved with
    | root => exact size
    | @push caller start stack pc s name ts xs ws y z vals parents child prior path site prep found _ =>
      have active : Provider.Current p policy (Composition.Supply p.records) a (entrySlots a args)
          ⟨caller,pc,s⟩ stack := ⟨start,typedPath use prior,typedHistory use path⟩
      have got := frames.prepare (child := proc) left inputs active site (by simp [findProc,found]) prep
      simp [entrySlots,Proc.slots,got.arity]

theorem Basis.atSite (current : Provider.Current p policy (source.mode.grant p) a (entrySlots a args) f stack) :
    ∃ input, Composition.Matches p.records input (shapes source p f.proc f.pc seed).shape.get f.slots := by
  obtain ⟨start,saved,path⟩ := current
  have size := path.frame_size.trans (base.arity left inputs saved)
  cases base with
  | frames use cert =>
    have seen : Provider.Current p policy (Composition.Supply p.records) a (entrySlots a args) f stack :=
      ⟨start,typedPath use saved,typedHistory use path⟩
    obtain ⟨rows,found,_,held⟩ := Composition.suppliedCurrent cert left inputs seen
    simpa only [shapes,information,Information.site,Thunk.get,found,Except.toOption,Option.getD_some,if_neg use] using held
  | widths use sizes =>
    simp only [shapes,information,Information.site,Thunk.get,if_pos use]
    have root := List.mem_of_find?_eq_some (by simpa only [Checked.findProc?_eq] using left)
    have entered := Provider.Arrival.root.saved saved
    have arity := path.frame_size.symm.trans size
    exact ⟨#[],Tags.matched (Tags.at_visit entered (visited path) root arity inputs) size⟩

end Vive.Compiler.Optimization
