-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.DequeFilter

/-! Close after any prefix of original residents. The caller chooses
    keeps, omissions and replacements. Settlement of transferred
    values outside these seven workers belongs to the caller. -/
namespace ViveProofs.Libraries.Authored.DequeFilter
open Vive.Core
open Reference (Value)
open Reference.Library.Collection.Ring (Request)
open Catalog

variable (lib : Inventory files) (ty : Ty)
abbrev Method (name : String) (r : Rule) := Worker lib name [ty] r
structure Family where
  start : Method lib ty "deque_filter" Retention.start
  probe : Method lib ty "deque_filter_probe" Retention.probe
  keep : Method lib ty "deque_filter_keep_current" Retention.keep
  next : Method lib ty "deque_filter_next" Retention.next
  put : Method lib ty "deque_filter_put" Retention.put
  leave : Method lib ty "deque_filter_omit" Retention.leave
  close : Method lib ty "deque_filter_close" Retention.close
def certify : Result (Family lib ty) := do
  let read n c := Worker.read lib n [ty] c
  return ⟨←read _ _,←read _ _,←read _ _,←read _ _,←read _ _,←read _ _,←read _ _⟩

variable {lib ty}
inductive Choice where
  | keep | remove | replace (x : Value)
def Choice.save (original : Value) (acc : Array Value) : Choice → Array Value
  | .keep => acc.push original
  | .remove => acc
  | .replace x => acc.push x
def retained (r : Request) (i : Nat) (acc : Array Value) : List Choice → Array Value
  | [] => acc
  | x::xs => retained r (i+1) (x.save (r.ring.at_ i) acc) xs

def begin_ (r : Request) : Cursor := ⟨Scan.initial r,Scan.begin_ r⟩
def pending (c : Cursor) (a : c.toScan.active) (v : Value) : Pending :=
  ⟨⟨c.toScan.take,c.sound.take a⟩,c.sound.pending,v⟩
def advance (c : Cursor) (a : c.toScan.active) : Choice → Cursor
  | .keep => ⟨c.toScan.keep,c.sound.keep a⟩
  | .remove => ⟨c.toScan.take,c.sound.take a⟩
  | .replace x => ⟨c.toScan.take.put x,(c.sound.take a).put c.sound.pending x⟩
def calls (f : Family lib ty) (c : Cursor) (a : c.toScan.active) : Choice → Prop
  | .keep => f.keep.runs c.keep
  | .remove => f.next.runs c.next ∧ f.leave.runs (pending c a c.toScan.item).leave
  | .replace x => f.next.runs c.next ∧ f.put.runs (pending c a x).put
inductive Walk (f : Family lib ty) : Cursor → List Choice → Cursor → Prop
  | stop : Walk f c [] c
  | step (a : c.toScan.active) (read : f.probe.runs c.probe) (choice : calls f c a x)
      (rest : Walk f (advance c a x) xs final) : Walk f c (x::xs) final

private theorem execute (f : Family lib ty) (c : Cursor) (xs : List Choice)
    (bound : c.seen+xs.length ≤ c.ring.len) :
    ∃ d, Walk f c xs d ∧ d.toRequest=c.toRequest ∧ d.seen=c.seen+xs.length ∧
      d.kept=retained c.toRequest c.seen c.kept xs := by
  induction xs generalizing c with
  | nil => exact ⟨c,.stop,rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at bound
    have a : c.toScan.active := by unfold Scan.active;omega
    let n := advance c a x
    have next : n.seen=c.seen+1 := by cases x <;> rfl
    have same : n.toRequest=c.toRequest := by cases x <;> rfl
    have kept : n.kept=x.save c.toScan.item c.kept := by cases x <;> rfl
    have chosen : calls f c a x := by
      cases x
      · exact f.keep.executes c
      · exact ⟨f.next.executes c,f.leave.executes _⟩
      · exact ⟨f.next.executes c,f.put.executes _⟩
    obtain ⟨d,walk,src,seen,out⟩ := ih n (by rw [next,same];omega)
    refine ⟨d,.step a (f.probe.executes c) chosen walk,src.trans same,?_,?_⟩
    · rw [seen,next,List.length_cons];omega
    · rw [out,same,next,kept];rfl

theorem Family.session (f : Family lib ty) (r : Request) (xs : List Choice) (bound : xs.length≤r.ring.len) :
    f.start.runs (DequeFilter.start r) ∧ ∃ c, Walk f (begin_ r) xs c ∧ c.toRequest=r ∧
      c.seen=xs.length ∧ c.kept=retained r 0 #[] xs ∧ f.close.runs c.close ∧ c.toScan.Recovered c.toScan.finish := by
  obtain ⟨c,walk,src,seen,out⟩ := execute f (begin_ r) xs (by change 0+xs.length≤_;simpa using bound)
  exact ⟨f.start.executes r,c,walk,src,seen.trans (Nat.zero_add _),out,f.close.executes c,c.sound.finish⟩

end ViveProofs.Libraries.Authored.DequeFilter
