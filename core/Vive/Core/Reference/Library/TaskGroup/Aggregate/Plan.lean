-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Inspect

/-! Link each local path and provider boundary into a
    certificate for the whole public aggregate. The count
    determines runtime iterations through induction, so
    selecting the certificate only needs the loop bodies. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (Boundary boundary linear)

structure Entry (c : Config) (p : Checked) (q : CheckedProc) (f : Methods src p) where
  new_ : Visit c p q .idle (first q) f.fresh.method.name unused
  init_ : new_.call.pre.out = (first q).slots
  refused : Finish c p q (new_.next false unused) false request
  denied : Terminal c p q (new_.next true live) (.allocate false) f.release.method.name false 1

def Entry.point {f : Methods src p} (e : Entry c p q f) : Point := e.new_.next true live

private def entry? (c : Config) (view : Boundary p) (q : CheckedProc) (f : Methods src p) : Option (Entry c p q f) := do
  let open_ ← visit? c view q .idle (first q) f.fresh.method.name unused
  if h : open_.call.pre.out = (first q).slots then
    let refused ← finish? c view q (open_.next false unused) false request
    let denied ← terminal? c view q (open_.next true live) (.allocate false) f.release.method.name false 1
    return ⟨open_,h,refused,denied⟩
  none

set_option genInjectivity false in
structure Submit (c : Config) (p : Checked) (q : CheckedProc) (f : Methods src p) (l : Layout) (pc : Nat) where
  visit : Visit c p q .idle (l.submit pc) f.submit.name callArgs
  before_ : visit.call.pre.out = (l.submit pc).slots
  at_ : Nat
  decline : Path c p q .idle (visit.next false (received false)) (l.pick at_ (num c.offset))
  read : Read c p q (visit.next true (received true)) (l.query at_)
  drain : Drain c p q l at_ f.query.method.name f.release.method.name

private def submit? (c : Config) (view : Boundary p) (q : CheckedProc) (f : Methods src p) (i : Sites) :
    Option (Submit c p q f i.layout i.submit) := do
  let l := i.layout
  let point := l.submit i.submit
  let use_ ← visit? c view q .idle point f.submit.name callArgs
  if h : use_.call.pre.out = point.slots then
    let decline ← path? c view q .idle (use_.next false (received false)) (l.pick i.query (num c.offset))
    let read ← i.heads.findSome? (read? c view q (use_.next true (received true)) (l.query i.query))
    let drain ← drain? c view q l i.query f.query.method.name f.release.method.name i.take_
    return ⟨use_,h,i.query,decline.down,read,drain⟩
  none

set_option genInjectivity false in
structure Plan (src : Program) (p : Checked) (q : CheckedProc) where
  f : Methods src p
  c : Config
  bad : c.bad = f.linked.task.bad
  plain : linear p q
  vacant : VacantLocals q q.decl.locals.length
  entry_ : Entry c p q f
  layout : Layout
  pc : Nat
  fill : Build c p q entry_.point f.signal.method.name layout pc
  submit : Submit c p q f layout pc

def select? (src : Program) (p : Checked) (q : CheckedProc) (caller : Caller src p q := {}) :
    Option (Plan src p q) := do
  let f ← methods? caller
  let i ← sites? q f
  let c ← config? f q i
  if h : c.bad = f.linked.task.bad ∧ linear p q ∧ VacantLocals q q.decl.locals.length then
    let view : Boundary p := ⟨boundary p,rfl⟩
    let first_ ← entry? c view q f
    let fill ← i.heads.findSome? (build? c view q first_.point f.signal.method.name i.layout i.submit)
    let submit ← submit? c view q f i
    return ⟨f,c,h.1,h.2.1,h.2.2,first_,i.layout,i.submit,fill,submit⟩
  none

end Vive.Core.Reference.Library.TaskGroup.Aggregate
