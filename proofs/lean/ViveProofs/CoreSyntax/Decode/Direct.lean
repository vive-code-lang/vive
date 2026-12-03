-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Prepared

/-! Direct control instructions. A successful jump or branch uses the
    address associated with each named target in the supplied map. -/
namespace ViveProofs.CoreSyntax.Decode
open Vive.Core
open Check (resolveLine)

inductive Control (label : String → Nat → Prop) : List String → Instr → Prop where
  | ok : Control label ["return","ok"] (.ret true)
  | err : Control label ["return","err"] (.ret false)
  | fault : Control label ["fault"] .fault
  | branch (ok : label yes left) (err : label no right) : Control label ["branch",yes,no] (.step .choice left right)
  | jump (target : label name i) : Control label ["jump",name] (.jump i)

def Direct (words : List String) := ∃ ins, Control (fun _ _ => True) words ins

theorem Control.direct (h : Control label words ins) : Direct words := by
  refine ⟨ins,?_⟩
  cases h with
  | ok => exact .ok
  | err => exact .err
  | fault => exact .fault
  | jump _ => exact .jump trivial
  | branch _ _ => exact .branch trivial trivial

theorem jump_iff (source : ln.words = ["jump",name]) :
    resolveLine p scope labels size pc ln none = .ok ins ↔ ∃ i, Label labels name i ∧ ins = .jump i := by
  cases h : labels[name]? <;>
    simp [resolveLine,source,h,Label,bind,Except.bind,pure,Except.pure,eq_comm]

theorem branch_iff (source : ln.words = ["branch",yes,no]) :
    resolveLine p scope labels size pc ln none = .ok ins ↔ ∃ left right,
      Label labels yes left ∧ Label labels no right ∧ ins = .step .choice left right := by
  cases a : labels[yes]? <;> cases b : labels[no]? <;>
    simp [resolveLine,source,a,b,Label,bind,Except.bind,pure,Except.pure,eq_comm]

theorem Control.read (h : Control (Label labels) ln.words ins) :
    resolveLine p scope labels size pc ln none = .ok ins := by
  generalize src : ln.words = words at h
  cases h with
  | ok | err | fault => simp [resolveLine,src,pure,Except.pure,bind,Except.bind]
  | jump target => exact (jump_iff src).mpr ⟨_,target,rfl⟩
  | branch yes no => exact (branch_iff src).mpr ⟨_,_,yes,no,rfl⟩

theorem direct_iff (d : Direct ln.words) :
    resolveLine p scope labels size pc ln none = .ok ins ↔ Control (Label labels) ln.words ins := by
  refine ⟨?_,Control.read⟩
  intro read
  obtain ⟨_,shape⟩ := d
  generalize src : ln.words = words at shape
  cases shape with
  | ok | err | fault =>
    simp [resolveLine,src,pure,Except.pure,bind,Except.bind] at read
    cases read
    constructor
  | jump _ =>
    obtain ⟨_,tgt,rfl⟩ := (jump_iff src).mp read
    exact .jump tgt
  | branch _ _ =>
    obtain ⟨_,_,yes,no,rfl⟩ := (branch_iff src).mp read
    exact .branch yes no

end ViveProofs.CoreSyntax.Decode
