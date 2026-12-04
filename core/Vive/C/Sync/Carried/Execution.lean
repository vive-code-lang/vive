-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Provider
import Vive.C.Sync.Carried.Plan

/-! Run an issued method with the prescribed allocation, mutex and count choices. A blocking lock may encounter any finite number of ordinary lock errors before acquisition. Every earlier refusal preserves its actual physical table. The complete execution then reaches the specified result and post-state with the exact provider and buffer journal. -/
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

def refuse (e : Choices) := {e with source := {e.source with denied := true}}
def picks (e : Choices) (n : Nat) : Lock.Service α := fun i _ => if i < n then refuse e else e

private theorem settled (seq_ : Chain bytes header text e h xs last) (off : n ≤ i) :
    ∃ es, IssuedAt bytes header text (picks e n) i h xs last es := by
  induction seq_ generalizing i with
  | nil => exact ⟨_,.nil⟩
  | next sent _ ih =>
    obtain ⟨es,call⟩ := sent
    obtain ⟨more,tail⟩ := ih (i := i+1) (by omega)
    exact ⟨_,.more (by simpa [picks,show ¬ i < n by omega] using call) tail⟩

private theorem repeated (err : Served header text (refuse e) h failed h bytes)
    (acts : Chain bytes header text e h xs last) (eq : m = i+n) :
    ∃ es, IssuedAt bytes header text (picks e m) i h (List.replicate n failed ++ xs) last es := by
  induction n generalizing i with
  | zero => exact settled acts (by omega)
  | succ n ih =>
    obtain ⟨a,step⟩ := err
    obtain ⟨b,tail⟩ := ih (i := i+1) (by omega)
    exact ⟨_,.more (by simpa [picks,show i < m by omega] using step) tail⟩

private theorem error (lib : Lock.Library header text) (ok : (Scenario.locked true refs).ready e x h old) :
    Served header text (refuse e) h (x.values.raw (.call (.lock true)) false) h bytes := by
  have step : Shared.Transition h.shared ((Role.call (.lock true)).request (refuse e).source x.handle x.values.full)
      ⟨h.shared,(Role.call (.lock true)).answer x.handle x.values.full false,[.lock x.handle e.source.actor true (some false)]⟩ :=
    .error ok.2.1 ok.1.1
  exact sends lib.shared step

theorem issues (lib : Lock.Library header text) (ok : s.ready e x h old) (nz : 0 < bytes.toNat) (n : Nat) :
    ∃ es, IssuedAt bytes header text (picks e (s.count n)) 0 h (x.values.ops s.role s.decision (s.count n))
      (s.final_ e x h old) es := by
  have ret := basic lib ok nz
  by_cases ord : s.retry = true
  · cases s <;> try contradiction
    rename_i wait refs
    cases wait <;> try contradiction
    exact repeated (error lib ok) ret (n := n) (Nat.zero_add n).symm
  · simp only [Scenario.count,ord,↓reduceIte]
    exact settled ret (Nat.le_refl _)

def Completes (pl : Plan u sym s.role) (header text : String) (e : Choices) (h : Heap α) (x : Input α) (old : Buf) (n : Nat) :=
  let xs := x.values.ops s.role s.decision (s.count n)
  let last := s.final_ e x h old
  let supply := picks e (s.count n)
  ∃ es, IssuedAt pl.ty.size header text supply 0 h xs last es ∧
    ∀ fuel, xs.length ≤ fuel → pl.run header text x supply h fuel = some ⟨x.values.out s.role s.decision,xs,last,es⟩

theorem Plan.executes (pl : Plan u sym s.role) (lib : Lock.Library header text) (ok : s.ready e x h old) (n : Nat) :
    Completes pl header text e h x old n := by
  obtain ⟨es,posts⟩ := issues lib ok pl.nonempty n
  exact ⟨es,posts,fun _ budget => pl.returns (s.allowed n) posts budget⟩

end Vive.C.Sync.Carried
