-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Stability
import Vive.Core.Native.ObjectC.Machine.Object

namespace Vive.Core.Native.ObjectC.Locals
open Reference
open Machine (Scope Cells Match Packed)
open C.Objects.Machine (Loan)
variable {ctx : Scope} {slots : Slots} {c : Cells} {x : Source} {t : ObjectShape}

variable {outer : List Cells} {pins : List Nat}

structure Holds (passed : Nat → Prop) (ctx : Scope) (c : Cells) (outer : List Cells) (pins : List Nat) (p : Loan) (t : ObjectShape) (v : Value) : Prop where
  origin : Bound passed ctx c outer pins p
  extent : p.off + t.layout.size ≤ p.captured.size
  fields : Packed p.captured t p.off v

def wrapped (indirect : Bool) (v : Value) := if indirect then Value.reference v else v

theorem owner (match_ : Match ctx base m slots c) (sig_ : Frozen passed need ctx c outer pins)
    (access : (ctx.kind x.slot).points → need x.slot)
    (par : Parent ctx x t) (live : liveAt slots x.slot = .ok v) :
    ∃ p item, (∀ width, x.owner c outer width = some p) ∧ v = wrapped x.indirect item ∧ Holds passed ctx c outer (x.slot::pins) p t item := by
  have vis := Machine.Scope.named par.1 (by unfold kind; split <;> intro e <;> cases e)
  obtain ⟨_,where_,held⟩ := match_.live vis live
  rw [par.1] at held
  cases via : x.indirect <;> simp only [kind,via,Bool.false_eq_true,if_false,if_true] at held
  · cases held with
    | @packed _ _ data size body =>
      refine ⟨⟨x.slot,0,.inline data,0,1⟩,v,?_,rfl,?_,by simp [size],body⟩
      · intro width
        simp [C.Objects.Locals.Source.owner,via,where_,C.Objects.Machine.Backing.get?]
      · have ty : ctx.kind x.slot = .object t := by simpa [kind,via] using par.1
        exact ⟨.here (ty.symm ▸ Home.object) (.head _),Option.join_eq_some.mpr where_⟩
  · cases held with
    | @loan _ _ ptr h body =>
      have root := ((sig_.extend (next := x.slot::pins) (fun _ h => .tail _ h)).active access (Option.join_eq_some.mpr where_)).2
      refine ⟨ptr,_,?_,rfl,root,h,body⟩
      intro width
      simp [C.Objects.Locals.Source.owner,via,where_,Loan.current_eq root.2]

theorem child {p : Loan} (found : ∀ width, x.owner c outer width = some p) (old : Holds passed ctx c outer pins p t v)
    (path : ObjectCodec.Path t fields child_ (x.offset+delta)) (ok : ObjectCodec.aligned t) :
    ∃ q item, readFields v fields = .ok item ∧ x.locate c outer delta child_.layout.size = some q ∧ Holds passed ctx c outer pins q child_ item := by
  obtain ⟨item,read,rep⟩ := path.load old.fields
  have space := (path.form ok).2
  let q := {p with off := p.off+x.offset+delta,length := 1}
  have fit : p.off+x.offset+delta+child_.layout.size ≤ p.captured.size := by have := old.extent; omega
  refine ⟨q,item,read,?_,old.origin,fit,?_⟩
  · simp [C.Objects.Locals.Source.locate,found,fit,guard,q]
  · simpa only [q,Nat.add_assoc] using rep

theorem use (match_ : Match ctx base m slots c) (sig_ : Frozen passed need ctx c outer pins)
    (access : (ctx.kind x.slot).points → need x.slot)
    (src : Selection ctx x place) (live : liveAt slots x.slot = .ok v) :
    ∃ ptr item, readPlace slots x.slot place = .ok item ∧
      x.locate c outer 0 src.leaf.layout.size = some ptr ∧ Holds passed ctx c outer (x.slot::pins) ptr src.leaf item := by
  obtain ⟨p,item,at_,eq,old⟩ := owner match_ sig_ access src.parent live
  obtain ⟨q,val,fields,loc,ok⟩ := child (delta := 0) at_ old src.path src.parent.2
  have root : readRoot slots x.slot place.indirect = .ok item := by
    cases via : x.indirect <;> simp [readRoot,live,src.direct,eq,wrapped,via,bind,Except.bind,pure,Except.pure]
  exact ⟨q,val,by simpa [readPlace,root,bind,Except.bind] using fields,loc,ok⟩

theorem pin {p : Loan} (root : Bound passed ctx c outer pins p) (dest : (ctx.kind i).points) (fit : i < c.size) :
    Signal passed ctx (c.set! i (some (.loan p))) outer pins (some i) := by
  intro j eq loc val
  cases eq
  simp [fit] at val
  subst loc
  refine ⟨dest,root.1,?_⟩
  rw [←root.2]
  cases dep : p.depth with
  | zero =>
    have diff : i ≠ p.slot := by intro eq; rw [eq,(root.1.direct dep).1.separate] at dest; cases dest
    simp [C.Objects.Machine.slot,diff]
  | succ n => rfl

theorem keep {p : Loan} (root : Bound passed ctx c outer pins p) (dest : ctx.kind i = .reference t) (fit : i < c.size) :
    Signal passed ctx (c.set! i (some (.loan p))) outer pins (some i) :=
  pin root (by simp [dest,Machine.Kind.points]) fit

end Vive.Core.Native.ObjectC.Locals
