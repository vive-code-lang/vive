-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Compacting.Retain

/-! Replacement sessions preserve the untouched prefix and suffix.
    Seeded sessions let the caller supply all copies before moving
    the original seed into the last selected cell. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Editing.Fill
open Reference (Value)
open Reference.Library.Collection.Compacting
variable (lib : Inventory files) (t : Ty)
def name (clone : Bool) := if clone then "slice_fill" else "slice_fill_with"
def take (clone : Bool) := if clone then "slice_fill_clone_next" else "slice_fill_visit"
def place (clone : Bool) := if clone then "slice_fill_clone_put" else "slice_fill_put"
def close (clone : Bool) := if clone then "slice_fill_cancel" else "slice_fill_finish"
structure Family where
  start : (c : Bool) → Method lib t (name c) (Catalog.Compacting.open_ false c)
  next : (c : Bool) → Method lib t (take c) (Catalog.Compacting.next c)
  put : (c : Bool) → Method lib t (place c) (Catalog.Compacting.put c)
  finish : (c : Bool) → Method lib t (close c) (Catalog.Compacting.close c)
  replace : Method lib t "slice_fill_replace" Catalog.Compacting.replace
  measure : Method lib t "slice_fill_remaining" Catalog.Compacting.measure
  seed : Method lib t "slice_fill_seed" Catalog.Compacting.seed
  last : Method lib t "slice_fill_last" Catalog.Compacting.last
def certify : Result (Family lib t) := do
  let read n r := Worker.read lib n [t] r
  return ⟨← Worker.both fun c => read (name c) (Catalog.Compacting.open_ false c),
    ← Worker.both fun c => read (take c) (Catalog.Compacting.next c),
    ← Worker.both fun c => read (place c) (Catalog.Compacting.put c),
    ← Worker.both fun c => read (close c) (Catalog.Compacting.close c),
    ←read _ _,←read _ _,←read _ _,←read _ _⟩

variable {lib t} (f : Family lib t)
structure At (s : Scan) (seed : Value) : Prop where
  next : ∀ c, (f.next c).runs ((task s seed seed).visit c)
  put : ∀ c v, (f.put c).runs ((task s.drop v seed).put c)
  replace : ∀ v, f.replace.runs (task s v).replace
  close : ∀ c, (f.finish c).runs ((task s seed seed).close c)
  last : f.last.runs (task s seed seed).last
theorem each (s : Scan) (seed : Value) : At f s seed :=
  ⟨fun c=>(f.next c).executes _,fun c _=>(f.put c).executes _,fun _=>f.replace.executes _,
    fun c=>(f.finish c).executes _,f.last.executes _⟩
def Filled (f : Family lib t) (s : Scan) (seed : Value) : List Value → Prop
  | [] => At f s seed
  | y::ys => At f s seed ∧ Filled f (s.move (.replace y)) seed ys
theorem steps (s : Scan) (seed) (ys) : Filled f s seed ys := by
  induction ys generalizing s with
  | nil => exact each _ _ _
  | cons _ _ ih => exact ⟨each _ _ _,ih _⟩
def after (s : Scan) (ys : List Value) := s.final (ys.map Change.replace)
def contents (s : Scan) (ys : List Value) := s.kept ++ (ys.take s.left ++ s.unread.drop ys.length) ++ s.suffix
theorem outcome (s : Scan) (ys) : (after s ys).vector=.buffer s.cap (contents s ys).toArray := by
  unfold after
  rw [Scan.finished,replacements]; rfl
theorem Family.session (f : Family lib t) (start : Start) (ys : List Value) :
    let s := start.scan false
    (f.start false).runs (start.spec false false) ∧ (start.valid false →
      Filled f s start.seed ys ∧ s.observed (ys.map Change.replace)=s.unread.take ys.length ∧
      (f.finish false).runs (Editing.finish (after s ys) s.cap (contents s ys))) := by
  let s := start.scan false
  refine ⟨(f.start false).executes _,fun _=>⟨steps f _ _ _,by simp [Scan.seen],?_⟩⟩
  have eq : (task (after s ys)).close false=Editing.finish (after s ys) s.cap (contents s ys) := by
    change (task (after s ys)).call _ (some #[none,some (after s ys).vector]) _=_
    rw [outcome]; rfl
  rw [←eq]; exact (f.finish false).executes _

private theorem add (s : Scan) (ys) (v) : after s (ys++[v])=(after s ys).move (.replace v) := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => exact ih (s.move (.replace y))
def released (s : Scan) (ys : List Value) (seed old : Value) :=
  let end_ := after s ys
  let t := task end_ seed seed
  let vector := Value.buffer s.cap (s.kept ++ (ys++[seed]) ++ s.suffix).toArray
  t.call #[some (t.token true),none,none] (some #[none,some vector,some old]) (end_.drop.put seed).size
theorem Family.seeded (f : Family lib t) (s : Scan) (ys originals : List Value) (seed last : Value)
    (lastCell : s.unread=originals++[last]) (length : ys.length=originals.length) :
    Filled f s seed ys ∧ s.observed (ys.map Change.replace)=originals ∧ f.last.runs (released s ys seed last) := by
  let end_ := after s ys
  have atEnd : end_.unread=[last] := by simp [end_,after,Scan.remain,lastCell,length]
  have hit : end_.current=some last := by simp [Scan.current,atEnd]
  have v : (end_.drop.put seed).vector=.buffer s.cap (s.kept++(ys++[seed])++s.suffix).toArray := by
    have eq : end_.drop.put seed=after s (ys++[seed]) := by
      rw [add]; change _=end_.move _; rw [Scan.move,hit]; rfl
    have size : (ys++[seed]).length=s.unread.length := by simp [lastCell,length]
    rw [eq,outcome]; unfold contents Scan.left
    rw [size,List.drop_length,←size,List.take_length,List.append_nil]
  refine ⟨steps f _ _ _,by simp [Scan.seen,lastCell,length],?_⟩
  have eq : (task end_ seed seed).last=released s ys seed last := by
    have single : ¬end_.left>1 := by simp [Scan.left,atEnd]
    simp only [task,Reference.Library.Collection.Compacting.Task.last,single,↓reduceIte,hit,v]
    rfl
  rw [←eq]; exact f.last.executes _
end Editing.Fill

end ViveProofs.Libraries.Authored
