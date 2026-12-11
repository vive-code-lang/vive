-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.MutableRing
import Vive.Core.Reference.Library.Collection.Ring.Interval

/-! Each selected open and put implements one logical
    replacement. The two-ended and indexed-run protocols
    share the same final resident law. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace MutableRing
open Reference.Library.Collection.Ring
variable (lib : Inventory files) (t : Ty) (m : Bool)
def prefix_ := if m then "deque_mut_slices_" else "deque_iter_mut_"
def name (b : Bool) := if m then (if b then "deque_mut_second_open" else "deque_mut_first_open")
  else if b then "deque_iter_mut_next_back" else "deque_iter_mut_next"
def startName := if m then "deque_as_mut_slices" else "deque_iter_mut"
def startRule := if m then Catalog.MutableRing.both else Catalog.MutableRing.start false
def measureName := prefix_ m++if m then "lengths" else "len"
abbrev Method (n : String) (r : Rule) := Worker lib n [t] r
structure Family where
  start : Method lib t (startName m) (startRule m)
  size : Method lib t (measureName m) (Catalog.MutableRing.measure m)
  get : (b : Bool)→Method lib t (name m b) (Catalog.MutableRing.pick (query m b))
  put : Method lib t (prefix_ m++"put") (Catalog.MutableRing.put (kind m))
  finish : Method lib t (prefix_ m++"close") Catalog.MutableRing.close
def certify : Result (Family lib t m) := do
  let read n r := Worker.read lib n [t] r
  return ⟨←read _ _,←read _ _,←Worker.both fun b=>read (name m b) (Catalog.MutableRing.pick (query m b)),←read _ _,←read _ _⟩
abbrev Range := Method lib t "deque_range_mut" (Catalog.MutableRing.start true)
def range : Result (Range lib t) := Worker.read lib _ _ _
variable {m lib t}
def placed (s : State m) (x : Edit) (ok : s.ready x) :=
  let a := s.visit x ok
  a.R.call [a.R.hold a.query,x.value,none] (some [none,none,some (s.move x).token])
theorem saved (s : State m) (x : Edit) (ok : s.ready x) : store _ (s.visit x ok)=placed s x ok := by
  have tok : (s.move x).token=(s.visit x ok).R.result (s.visit x ok).query x.value := by
    rw [State.move,dif_pos ok];exact (s.visit x ok).same
  unfold placed;rw [tok];rfl
structure At (g : Family lib t m) (s : State m) (x : Edit) : Prop where
  length : g.size.runs (s.req.size m)
  visit : (g.get x.side).runs (find _ (s.case_ x))
  put : ∀ ok,g.put.runs (placed s x ok)
theorem each (f : Family lib t m) (s : State m) (x) : At f s x :=
  ⟨f.size.executes _,(f.get _).executes _,fun h=>by rw [←saved];exact f.put.executes _⟩
def Trace (g : Family lib t m) (s : State m) : List Edit → Prop
  | []=>g.finish.runs s.req.close
  | x::xs=>At g s x ∧ Trace g (s.move x) xs
theorem trace (f : Family lib t m) (s : State m) (xs) : Trace f s xs := by
  induction xs generalizing s with
  | nil=>exact f.finish.executes _
  | cons x xs ih=>exact ⟨each f s x,ih _⟩
structure Report (f : Family lib t m) (s : State m) (xs : List Edit) : Prop where
  calls : Trace f s xs
  result : f.finish.runs (s.final xs).req.close
  fields : (s.final xs).attrs=s.attrs
  resident : ∀ j<s.req.len, (s.final xs).req.ring.at_ j=State.replay j (s.req.ring.at_ j) (s.log xs)
theorem Family.session (f : Family lib t m) (s : State m) (xs : List Edit) : Report f s xs :=
  ⟨trace f _ _,f.finish.executes _,s.attributes _,fun _ h=>s.resident xs h⟩
theorem Family.iteration (f : Family lib t false) (r : Request) (xs : List Edit) :
    f.start.runs (r.start false) ∧ Report f (State.all r) xs ∧ ((State.all r).positions xs).Nodup :=
  ⟨f.start.executes _,f.session _ _,((State.all r).bounded xs).2.1⟩
theorem Family.range (f : Family lib t false) (method : Range lib t) (r : Request) (xs : List Edit) :
    method.runs (r.start true) ∧ ∀ h,Report f (State.range r h) xs ∧ ((State.range r h).positions xs).Nodup :=
  ⟨method.executes _,fun h=>⟨f.session _ _,((State.range r h).bounded xs).2.1⟩⟩
theorem Family.runs (f : Family lib t true) (r : Request) (xs : List Edit) :
    let s:=State.runs r
    f.start.runs r.pair ∧ Report f s xs ∧ (s.final xs).req.lo=r.ring.first ∧ (s.final xs).req.hi=r.ring.second :=
  ⟨f.start.executes _,f.session _ _,((State.runs r).fixed xs).1.trans (State.runs r).proper.1,
    ((State.runs r).fixed xs).2.trans (State.runs r).proper.2⟩
end MutableRing

end ViveProofs.Libraries.Authored
