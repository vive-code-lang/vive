-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Plan
import Vive.C.Sync.Carried.Typed.Retries

/-! Return from the selected typed method under the installed provider. The receipt contains the exact status, all live parameter slots, the final reservation ledger and shared table, and the full mixed script and raw provider journal. The priorities and launch policy are arbitrary. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
variable {f : Ref p}
variable {s : Scenario} {old : Value} {j : Shared.External} {w : World} {cfg : Options}

def frame (full expected : Slots) := full.toList.take expected.size = expected.toList

private theorem output {v : Head p} {t : Thread} (yes : result r d v) (at_ : v.at (world (x.withMem mem)) t) :
    ∃ xs bs, t = .returned (.returned d.ok xs) noGrants bs ∧ frame xs (slots x r d.ok) := by
  cases v
  · contradiction
  · rename_i ok cs
    obtain ⟨rfl,eq⟩ := of_decide_eq_true yes
    obtain ⟨bs,rfl⟩ := at_
    refine ⟨_,bs,rfl,?_⟩
    unfold frame slots
    rw [cells]
    simp only [Env.slots,Array.size_map,Array.toList_map,←List.map_take,eq]

def Receipt (q : Core.CheckedProc) (x : Sample) (s : Scenario) (retries : Nat) (lib : Installed text)
    (e : Services) (p : Core.Checked) (cfg : Options) (banks : Array System.Row) (admit : Permit) (clk : Clock) (w : World) (h : Host)
    (table : Shared.Heap Value) :=
  let commands := s.role.calls s.decision (s.count retries)
  ∃ n xs bs v k,
    Hosted.run (driver lib e) p cfg x.policy (entry q x s.role banks) (w,h) (span clk 0 n) admit =
      .ok (.returned (.returned s.decision.ok xs) noGrants bs,v,k) ∧
    frame xs (slots x s.role s.decision.ok) ∧ v.memory = finalMem x.policy x.mem s.role s.decision ∧
    k.heap = table ∧ journal k = journal h ++ commands.filterMap (note x) ∧ k.words = h.words ∧
    Stream lib e x ⟨x.mem,h⟩ commands ⟨v.memory,k⟩

theorem Plan.returns (pl : Plan f s.role) (m : w.memory = x.mem) (offers : Supplies s lib e j x h old (s.count n)) (clk : Clock) :
    Receipt f.body x s n lib e p cfg banks admit clk w h (expected s j x h old) := by
  obtain ⟨k,stream,table⟩ := offers
  have path := pl.valid (s.allowed n)
  unfold Passed at path
  cases got : route f s.role (s.role.calls s.decision (s.count n)) with
  | none => simp [got] at path
  | some dest =>
    rw [got] at path
    obtain ⟨len,t,v,run,own,mem⟩ := runs (options := cfg) (admit := admit) (banks := banks) pl.1 got stream m clk
    obtain ⟨xs,bs,rfl,staged⟩ := output (x := x) path own
    exact ⟨len,xs,bs,v,k,run,staged,mem,table,stream.recorded.1,stream.recorded.2,by rw [mem]; exact stream⟩

theorem Selection.returns (g : Selection p q name s.role) (lib : Installed text) (m : w.memory = x.mem)
    (ok : Ready s j x h old) (fund : Funded s.role s.decision x.policy x.mem) (n : Nat) (clk : Clock) :
    Receipt q x s n lib (picks j (h.past.length + s.count n)) p cfg banks admit clk w h (expected s j x h old) := by
  have ret := g.plan.returns (lib := lib) (cfg := cfg) (banks := banks) (admit := admit) m (provided ok fund n) clk
  rw [g.selected] at ret; exact ret

end Vive.C.Sync.Carried.Typed
