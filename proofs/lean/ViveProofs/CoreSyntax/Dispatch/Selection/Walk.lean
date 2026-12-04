-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Selection.Graph
import Vive.Core.Reference.Library.Execution

/-! The jump and equality tests of a checked indexed call preserve
    every slot, saved caller and memory cell at every step. A hit
    takes one test per target through the selected ordinal. A miss
    takes all the tests and enters the invalid-index continuation. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core Reference
open Machine (advance exec Continuation)

inductive Travel (p : Checked) (policy : RunPolicy) (q : CheckedProc) (s : Slots)
    (ks : List Continuation) (m : Memory) : Nat → Nat → Nat → Prop where
  | here : Travel p policy q s ks m pc pc 0
  | transit (run : advance p policy ⟨q,src,s⟩ ks m = .ok (.next ⟨q,mid,s⟩ ks m))
      (more : Travel p policy q s ks m mid dst n) : Travel p policy q s ks m src dst (n+1)

theorem Travel.executes (walk : Travel p policy q s ks m src dst n) (fuel : Nat) :
    exec p policy (fuel+n) ⟨q,src,s⟩ ks m = exec p policy fuel ⟨q,dst,s⟩ ks m := by
  induction walk with
  | here => rfl
  | transit step _ ih => simpa [←Nat.add_assoc,exec,step,bind,Except.bind] using ih

private theorem compare_ {q : CheckedProc} {pc yes no : Nat}
    (at_ : q.code[pc]? = some (.step (.cmp .eq (.reg slot_) (.lit lit)) yes no))
    (ordinal : lit.toNat = i) (value : readArg s (.reg slot_) = .ok v) :
    advance p policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,if v.toNat = i then yes else no,s⟩ ks m) := by
  have cmp : runOp policy s m (.cmp .eq (.reg slot_) (.lit lit)) = .ok ⟨v == lit,s,m⟩ := by
    change (do let x ← readArg s (.reg slot_)
               return ({ok := x == lit,slots := s,mem := m} : Effect)) = Except.ok _
    rw [value]; rfl
  simpa [←ordinal,UInt64.toNat_inj] using Library.advance_step (p := p) (stack := ks) at_ cmp

theorem Chain.hit (chain : Chain q f k names pc) (value : readArg s (.reg f.tag) = .ok v)
    (hit : names[j]? = some name) (position : v.toNat = k+j) :
    ∃ dest, Invokes q f dest name ∧ Travel p policy q s ks m pc dest (j+1) := by
  induction chain generalizing j with
  | miss => simp at hit
  | @target arm more pos lit i target rest cmp ord call tail ih =>
    have step := compare_ (p := p) (m := m) (ks := ks) (policy := policy) cmp ord value
    cases j with
    | zero =>
      cases Option.some.inj hit
      simp [position] at step
      exact ⟨_,call,.transit step .here⟩
    | succ j =>
      obtain ⟨dest,inv,way⟩ := ih (j := j) hit (by omega)
      rw [if_neg (by omega)] at step
      exact ⟨dest,inv,.transit step way⟩

theorem Chain.outside (chain : Chain q f k names pc) (value : readArg s (.reg f.tag) = .ok v)
    (invalid_ : k+names.length ≤ v.toNat) :
    Travel p policy q s ks m pc f.invalid names.length := by
  induction chain with
  | miss => exact .here
  | target cmp ord _ _ ih =>
    have step := compare_ (p := p) (m := m) (ks := ks) (policy := policy) cmp ord value
    simp only [List.length_cons] at invalid_
    rw [if_neg (by omega)] at step
    exact .transit step (ih (by omega))

private theorem Layout.jumped (l : Layout q f d entry first) :
    advance p policy ⟨q,entry,s⟩ ks m = .ok (.next ⟨q,first,s⟩ ks m) := by
  simp [advance,l.start,pure,Except.pure]

theorem Layout.selected (l : Layout q f d entry first) (value : readArg s (.reg f.tag) = .ok v)
    (hit : d.targets[v.toNat]? = some name) :
    ∃ dest, Invokes q f dest name ∧ Travel p policy q s ks m entry dest (v.toNat+2) := by
  obtain ⟨dest,inv,way⟩ := l.targets.hit (p := p) (ks := ks) (m := m) (policy := policy) value hit (by simp)
  exact ⟨_,inv,.transit l.jumped way⟩

theorem Layout.missed (l : Layout q f d entry first) (value : readArg s (.reg f.tag) = .ok v)
    (out : d.targets[v.toNat]? = none) :
    Travel p policy q s ks m entry f.invalid (d.targets.length+1) := by
  apply Travel.transit l.jumped
  exact l.targets.outside value (by simpa using out)

end ViveProofs.CoreSyntax.Dispatch.Selection
