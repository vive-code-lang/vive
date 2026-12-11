-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Compacting
import Vive.Core.Reference.Library.Collection.Compacting.History

/-! A complete vector-retention session can be closed after
    any sequence of visits. Each extracted or replaced item
    comes from the original selected interval. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Editing
open Reference (Value)
open Reference.Library.Collection.Compacting
abbrev Input := Reference.Library.Collection.Compacting.Task
abbrev Method (lib : Inventory files) (t : Ty) (n : String) (r : Rule) := Worker lib n [t] r
def task (s : Scan) (item := Value.word 0) (seed := Value.word 0) : Input := ⟨s,seed,item⟩
def visit (s : Scan) (x : Value) : Reader.Visit := ⟨task s.drop x,Nat.zero_lt_succ _⟩
def finish (s : Scan) (cap : Nat) (contents : List Value) :=
  (task s).call #[some s.token,none] (some #[none,some (.buffer cap contents.toArray)]) s.size
def result (s : Scan) (cmds : List Change) := s.kept++transform s.unread cmds++s.suffix
theorem completed (s : Scan) (cmds) : (task (s.final cmds)).close false=finish (s.final cmds) s.cap (Editing.result s cmds) := by
  change (task (s.final cmds)).call _ (some #[none,some (s.final cmds).vector]) _=_
  rw [Scan.finished]; rfl

namespace Retain
variable (lib : Inventory files) (t : Ty)
def name (full : Bool) := if full then "vector_retain" else "vector_extract_if"
structure Family where
  start : (full : Bool) → Method lib t (name full) (Catalog.Compacting.open_ full false)
  probe : Method lib t "vector_retain_probe" Catalog.Compacting.probe
  next : Method lib t "vector_retain_visit" (Catalog.Compacting.next false)
  put : Method lib t "vector_retain_refill" Catalog.Compacting.refill
  skip : Method lib t "vector_retain_omit" Catalog.Compacting.discard_
  keep : Method lib t "vector_retain_keep" Catalog.Compacting.keep
  remove : Method lib t "vector_retain_remove" Catalog.Compacting.remove
  close : Method lib t "vector_retain_finish" (Catalog.Compacting.close false)
def certify : Result (Family lib t) := do
  let read n r := Worker.read lib n [t] r
  return ⟨← Worker.both fun full => read (name full) (Catalog.Compacting.open_ full false),
    ←read _ _,←read _ _,←read _ _,←read _ _,←read _ _,←read _ _,←read _ _⟩
variable {lib t} (f : Family lib t)
structure At (s : Scan) : Prop where
  probe : f.probe.runs (task s).probe
  next : f.next.runs ((task s).visit false)
  refill : ∀ v, f.put.runs ((task s.drop v).put false)
  skip : f.skip.runs (task s.drop).skip
  keep : f.keep.runs (task s).keep
  remove : f.remove.runs (task s).remove
theorem each (s : Scan) : At f s :=
  ⟨f.probe.executes _,f.next.executes _,fun x=>f.put.executes (visit s x),f.skip.executes _,f.keep.executes _,f.remove.executes _⟩
def Visits (f : Family lib t) (s : Scan) : List Change → Prop
  | [] => At f s
  | c::cs => At f s ∧ Visits f (s.move c) cs
theorem visits (s : Scan) (cmds) : Visits f s cmds := by
  induction cmds generalizing s with
  | nil => exact each _ _
  | cons _ _ ih => exact ⟨each _ _,ih _⟩
structure Report (s : Scan) (cmds : List Change) : Prop where
  calls : Visits f s cmds
  seen : s.observed cmds=s.unread.take cmds.length
  rest : (s.final cmds).unread=s.unread.drop cmds.length
  close : f.close.runs (Editing.finish (s.final cmds) s.cap (Editing.result s cmds))
theorem report (s : Scan) (cmds) : Report f s cmds :=
  ⟨visits f s cmds,s.seen cmds,s.remain cmds,by rw [←completed]; exact f.close.executes _⟩
theorem Family.session (f : Family lib t) (s : Start) (full : Bool) (cmds : List Change) :
    (f.start full).runs (s.spec full false) ∧ (s.valid full → Report f (s.scan full) cmds) :=
  ⟨(f.start full).executes _,fun _=>report f _ _⟩
def choices (s : Scan) (p : Value → Bool) := s.unread.map fun x => if p x then Change.keep else .extract
theorem Family.filter (f : Family lib t) (s : Scan) (p : Value → Bool) :
    let cmds := choices s p
    Visits f s cmds ∧ f.close.runs (Editing.finish (s.final cmds) s.cap (s.kept++s.unread.filter p++s.suffix)) := by
  have eq : result s (choices s p)=s.kept++s.unread.filter p++s.suffix := by
    unfold Editing.result choices; rw [Reference.Library.Collection.Compacting.filter]
  exact ⟨visits f _ _,eq ▸ (report f s _).close⟩
end Retain
end Editing

end ViveProofs.Libraries.Authored
