-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Completion
import Vive.C.Sync.Carried.Allocator
import Vive.C.Sync.Carried.Publication
import Vive.C.Sync.Carried.Inventory

/-! Relate one selected typed method to its actual emitted worker. Both sides perform the same sequence of buffer and provider operations. The live source frame is the projection of the C frame, and the entire typed provider table after the call is the projection of the new physical table. The global backing invariant supplies the local disjointness condition and is preserved by each completed operation. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}
open Core.Reference (Value Memory)
open Core.Reference.Library.SharedCell (full handle guardValue)
variable {view : α → Value}
open Typed (Host Options Permit)
open Core.Reference.Scheduler (World)
open Core.Reference.Interleaving.Segments (Clock)
variable {q : Core.CheckedProc} {src : Core.Checked} {state : Host} {w : World}

structure Linked (src : Core.Checked) (q : Core.CheckedProc) (u : TranslationUnit) (sym name : String) (op : Role) where
  source : Typed.Selection src q name op
  target : Plan u sym op

def linkWith (found : src.findProc? name = some q) (u : TranslationUnit) (sym : String) (op : Role)
    (seen : Programs u) : Option (Linked src q u sym name op × Programs u) := do
  let source ← Typed.select found op
  let (target,seen) ← planWith u sym op seen
  return (⟨source,target⟩,seen)

def link? (found : src.findProc? name = some q) (u : TranslationUnit) (sym : String) (op : Role) :
    Option (Linked src q u sym name op) :=
  (linkWith found u sym op {}).map Prod.fst

def Common (src : Core.Checked) (q : Core.CheckedProc) (s : Scenario) (pl : Plan u sym r)
    (lib : Runtime.Installed text) (header : String) (e : Choices) (view : α → Value) (x : Input α) (old : Buf)
    (cfg : Options) (pol : Core.RunPolicy) (banks : Array System.Row) (admit : Permit) (clk : Clock)
    (w : World) (state : Host) (h : Heap α) (n : Nat) :=
  let input := sample view x pol w.memory
  let choices := Typed.picks e.source (state.past.length + s.count n)
  let steps := s.role.calls s.decision (s.count n)
  let after_ := s.final_ e x h old
  let asks := picks e (s.count n)
  let physical_ := steps.map (Call.physical x.values)
  Typed.Receipt q input s n lib choices src cfg banks admit clk w state (project view after_) ∧
    ∃ (out : Exit UInt64 α) (es : List (Lock.Effect α)), out.status = .ofBool s.decision.ok ∧ visible view out s.role = Typed.slots input s.role s.decision.ok ∧
      Lock.IssuedAt pl.ty.size header text asks 0 h physical_ after_ es ∧
      ∀ fuel, physical_.length ≤ fuel → pl.run header text x asks h fuel = some ⟨out,physical_,after_,es⟩

variable (ln : Linked src q u sym name s.role) (lib : Runtime.Installed text) (support : Lock.Library header text)
    (ok : s.ready e x h old) (same : state.heap = project view h)

include ln lib support ok same

theorem Linked.matches_ (private_ : Exclusive h x s) (supply : Agreed s.role e pol w.memory ln.target.ty.size) (n : Nat) :
    Common src q s ln.target lib header e view x old cfg pol banks admit clk w state h n := by
  let src_ := sample view x pol w.memory
  have ret := ln.source.returns (x := src_) (w := w) (cfg := cfg) (admit := admit) (banks := banks) lib rfl
    (applies same ok) (funded supply ok) n clk
  have eq : Typed.expected s e.source src_ state (payloadAt view h old) = project view (s.final_ e x h old) := by
    unfold Typed.expected; rw [same]; exact (corresponds ok private_).symm
  rw [eq] at ret
  obtain ⟨es,issued,run⟩ := ln.target.executes support ok n
  refine ⟨ret,x.values.out s.role s.decision,es,status s,visible_eq s,?_,?_⟩
  · rw [physical]; exact issued
  · rw [physical]; exact run

theorem Linked.preserves (inv : Packed h) (owns : attached s x old)
    (supply : Agreed s.role e pol w.memory ln.target.ty.size) (n : Nat) :
    Common src q s ln.target lib header e view x old cfg pol banks admit clk w state h n ∧ Packed (s.final_ e x h old) :=
  ⟨ln.matches_ lib support ok same (inv.exclusive ok owns) supply n,inv.preserved ok owns⟩

theorem Linked.realizes (inv : Packed h) (owns : attached s x old) (n : Nat) :
    Common src q s ln.target lib header e view x old cfg (policy e w.memory ln.target.ty.size) banks admit clk w state h n ∧
      Packed (s.final_ e x h old) :=
  ln.preserves lib support ok same inv owns agreed n

end Vive.C.Sync.Carried
