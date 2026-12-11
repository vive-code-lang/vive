-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Record
import Vive.Core.Native.ViewC.Motion.Frame
import Vive.Core.Reference.FrameOccupancy.Composition.Contract

/-! Each word required at the entry is an initialized source
    parameter, carried by the worker's corresponding object. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

open Core Reference
open FrameOccupancy.Composition (Inputs)
open Native.ViewC.Motion (Frame)

theorem entry {q : CheckedProc} {w : C.Views.Worker} (f : Native.ViewC.Motion.Frame q w)
    (init : Inputs types q.decl args) (state : Storage w.params.length m args c) :
    Recorded f.plan w w.entry (C.Views.inherit c ++ Array.replicate w.locals.length none) := by
  refine ⟨?_,by simp [f.initial.1]⟩
  intro p hit
  obtain ⟨_,decl⟩ := f.initial.2 _ hit
  let j := addr w.vars p
  change (q.decl.args[j]?).any _ at decl
  cases header : q.decl.args[j]? with
  | none => simp [header] at decl
  | some arg =>
    simp only [header,Option.any_some,Bool.and_eq_true,beq_iff_eq] at decl
    obtain ⟨v,read,shape⟩ := init.stored j _ header decl.1
    rw [decl.2] at shape
    cases v <;> try contradiction
    rename_i x
    have right := (List.getElem?_eq_some_iff.mp header).1
    have hv : args[j]? = some (some (.word x)) := by rw [getElem?_pos args j (init.arity.symm ▸ right),←getElem!_pos]; exact congrArg some read
    have live := state.inherit.atWord hv
    have ix := (Array.getElem?_eq_some_iff.mp live).1
    refine ⟨x,resident ?_⟩
    change readWord _ j = some x
    simp only [readWord,Array.getElem?_append_left ix,live]

end ViveProofs.Renderer.Views.Motion
