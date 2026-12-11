-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Joining

/-! A join session visits the intercalated row sequence.
    At every initialized prefix, retry lends the same original
    again and partial recovery returns precisely the supplied
    clones. Direct word joining computes this sequence itself. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Joining
open Reference (Value)
open Reference.Library.Collection.Joining
variable (lib : Inventory files) (t : Ty) (m : Bool)
def name := if m then "slice_join" else "slice_concat"
abbrev Method (s : String) (r : Rule) := Worker lib (name m++s) [t] r
def close (early : Bool) := if early then "_into_partial" else "_finish"
structure Family where
  start : Method lib t m "" (Catalog.Joining.begin_ m)
  next : Method lib t m "_next" (Catalog.Joining.next m)
  put : Method lib t m "_put" (Catalog.Joining.put m)
  retry : Method lib t m "_retry" (Catalog.Joining.retry m)
  finish : (early : Bool) → Method lib t m (close early) (Catalog.Joining.close m early)
def certify : Result (Family lib t m) := do
  let read n r := Worker.read lib n [t] r
  return ⟨←read _ _,←read _ _,←read _ _,←read _ _,←Worker.both fun e=>read (name m++close e) (Catalog.Joining.close m e)⟩
def intercalated (r : Request) := List.intercalate (r.gap m) (r.rows.entries.map (·.items.toList))
theorem exact_ (r : Request) : r.xs m=intercalated m r := interleaved ..
variable {lib t m} (f : Family lib t m)
structure VisitAt (s : State m) (h : s.live) : Prop where
  retry : f.retry.runs (s.landed h).retry
  lendAgain : f.next.runs (s.landed h).next
  same : (s.landed h).cur.unread=s.cur.unread
  put : ∀ x,f.put.runs ((s.landed h).store x (s.target h))
  settled : ∀ x,s.apply x=(s.landed h).put x (s.target h)
theorem step (s : State m) (h : s.live) : VisitAt f s h :=
  ⟨f.retry.executes _,f.next.executes _,s.kept h,fun x=>f.put.executes ⟨_,s.target h,x⟩,fun _=>dif_pos h⟩
def finished (s : State m) (r : Request) (ys : List Value) (early : Bool) :=
  s.call [s.token,none] <| if early || ys.length=r.total m then some [none,some (r.vector m ys)] else none
structure At (s : State m) (r : Request) (ys : List Value) : Prop where
  next : f.next.runs s.next
  originals : s.cur.unread=(intercalated m r).drop ys.length
  pending : ∀ h,VisitAt f s h
  finish : ∀ e,(f.finish e).runs (finished s r ys e)
theorem each (r : Request) (ok : r.ok m) (ys : List Value) (len : ys.length≤r.total m) :
    At f ((State.initial r m ok).final ys) r ys := by
  let b := State.initial r m ok
  let s := b.final ys
  have before : b.cur.unread=r.xs m := Cursor.start_unread
  have length : ys.length≤b.n := by unfold State.n;rw [before];exact len
  obtain ⟨rec_,dst,unread⟩ := b.arrived ys length
  have src : s.src=r := rec_
  have items : s.items=ys := dst
  rw [before] at unread
  have eq : (!decide s.live)=decide (ys.length=r.total m) := by
    have sized := s.length
    rw [src,items] at sized
    by_cases done : s.cur.unread=[]
    · have l : ys.length=r.total m := by simpa [done] using sized
      simp [State.live,done,l]
    · have l : ys.length≠r.total m := by have := List.length_pos_iff.mpr done;omega
      simp [State.live,done,l]
  refine ⟨f.next.executes _,?_,fun h=>step f s h,?_⟩
  · rw [←exact_];exact unread
  · intro e
    have same : s.finish e=finished s r ys e := by simp only [State.finish,finished,eq,State.vector,src,items]
    rw [←same];exact (f.finish e).executes _
theorem Family.session (f : Family lib t m) (r : Request) :
    f.start.runs (State.spec m r) ∧ ∀ (ok : r.ok m),
      let s := State.initial r m ok
      s.token=State.tokenAt r m ∧ ∀ (ys : List Value),ys.length≤r.total m → At f (s.final ys) r ys :=
  ⟨f.start.executes _,fun ok=>⟨State.token_init ok,fun ys h=>each f r ok ys h⟩⟩
abbrev Direct (lib : Inventory files) := Worker lib "slice_join_words" [] Catalog.Joining.words
def direct (lib : Inventory files) : Result (Direct lib) := Worker.read lib _ _ _
theorem Direct.result (d : Direct lib) (r : Words.Input) :
    d.runs (r.val.call true (r.val.vector true (intercalated true r.val))) := by
  rw [←exact_]; exact d.executes r
end Joining

end ViveProofs.Libraries.Authored
