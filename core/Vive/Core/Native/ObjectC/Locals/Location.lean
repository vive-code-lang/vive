-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Rule
import Vive.Core.Native.ObjectC.Machine.Object

namespace Vive.Core.Native.ObjectC.Locals
open Reference
open Machine (Scope Cells Match Packed)
open C.Objects.Machine (Loan)
variable {ctx : Scope} {slots : Slots} {c : Cells} {x : Source} {t : ObjectShape}

def bound (ctx : Scope) (c : Cells) (p : Loan) :=
  (∃ s, ctx.kind p.slot = .object s) ∧ c[p.slot]?.join = some (.inline p.captured)

/-- At the dereference, the loan still points to the same local
    aggregate contents. The target fetches that current aggregate. -/
def Signal (ctx : Scope) (c : Cells) (need : Option Nat) :=
  ∀ i, need = some i → ∀ p, c[i]?.join = some (.loan p) → bound ctx c p

theorem silent (h : need = none) : Signal ctx c need := by intro _ e; rw [h] at e; cases e

def need (x : Source) := if x.indirect then some x.slot else none

structure Holds (ctx : Scope) (c : Cells) (p : Loan) (t : ObjectShape) (v : Value) : Prop where
  origin : bound ctx c p
  extent : p.off + t.layout.size ≤ p.captured.size
  fields : Packed p.captured t p.off v

def wrapped (indirect : Bool) (v : Value) := if indirect then Value.reference v else v

theorem owner (match_ : Match ctx base m slots c) (sig_ : Signal ctx c (need x))
    (par : Parent ctx x t) (live : liveAt slots x.slot = .ok v) :
    ∃ p item, x.owner c = some (p.slot,p.off) ∧ v = wrapped x.indirect item ∧ Holds ctx c p t item := by
  obtain ⟨_,where_,held⟩ := match_.live live
  rw [par.1] at held
  cases via : x.indirect <;> simp only [kind,via,Bool.false_eq_true,if_false,if_true] at held
  · cases held with
    | @packed _ _ data size body =>
      refine ⟨⟨x.slot,0,data⟩,v,by simp [C.Objects.Locals.Source.owner,via],rfl,?_,by simp [size],body⟩
      exact ⟨⟨t,by simpa [kind,via] using par.1⟩,Option.join_eq_some.mpr where_⟩
  · cases held with
    | @loan _ _ ptr h body =>
      refine ⟨_,_,by simp [C.Objects.Locals.Source.owner,via,where_],rfl,?_,h,body⟩
      exact sig_ _ (by simp [need,via]) _ (Option.join_eq_some.mpr where_)

theorem child {p : Loan} (found : x.owner c = some (p.slot,p.off)) (old : Holds ctx c p t v)
    (path : ObjectCodec.Path t fields child_ (x.offset+delta)) (ok : ObjectCodec.aligned t) :
    ∃ q item, readFields v fields = .ok item ∧ x.locate c delta child_.layout.size = some q ∧ Holds ctx c q child_ item := by
  obtain ⟨item,read,rep⟩ := path.load old.fields
  have space := (path.form ok).2
  let q := {p with off := p.off+x.offset+delta}
  have fit : p.off+x.offset+delta+child_.layout.size ≤ p.captured.size := by have := old.extent; omega
  refine ⟨q,item,read,?_,old.origin,fit,?_⟩
  · simp [C.Objects.Locals.Source.locate,found,Option.join_eq_some.mp old.origin.2,fit,guard,q]
  · simpa only [q,Nat.add_assoc] using rep

theorem use (match_ : Match ctx base m slots c) (sig_ : Signal ctx c (need x))
    (src : Selection ctx x place) (live : liveAt slots x.slot = .ok v) :
    ∃ ptr item, readPlace slots x.slot place = .ok item ∧
      x.locate c 0 src.leaf.layout.size = some ptr ∧ Holds ctx c ptr src.leaf item := by
  obtain ⟨p,item,at_,eq,old⟩ := owner match_ sig_ src.parent live
  obtain ⟨q,val,fields,loc,ok⟩ := child (delta := 0) at_ old src.path src.parent.2
  have root : readRoot slots x.slot place.indirect = .ok item := by
    cases via : x.indirect <;> simp [readRoot,live,src.direct,eq,wrapped,via,bind,Except.bind,pure,Except.pure]
  exact ⟨q,val,by simpa [readPlace,root,bind,Except.bind] using fields,loc,ok⟩

theorem keep {p : Loan} (root : bound ctx c p) (dest : ctx.kind i = .reference t) (fit : i < c.size) :
    Signal ctx (c.set! i (some (.loan p))) (some i) := by
  obtain ⟨⟨s,ty⟩,ok⟩ := root
  have diff : i ≠ p.slot := by intro h; rw [h,ty] at dest; cases dest
  intro j slot loc val
  cases slot
  simp [fit] at val
  subst loc
  exact ⟨⟨s,ty⟩,by simpa [diff] using ok⟩

end Vive.Core.Native.ObjectC.Locals
