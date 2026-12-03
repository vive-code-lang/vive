-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.WordFlow

/-! A private call can select a worker dedicated to a tuple of input
values. These are hypotheses at the worker entry and proof obligations
at every reached call that selects it. -/

namespace Vive.Compiler.Optimization
open Core Reference Correspondence.Frame

structure Worker where
  source : String
  name : String
  parameters : List (Nat × UInt64) := []
  deriving DecidableEq

def Worker.ordinary (name : String) : Worker := ⟨name,name,[]⟩

def Worker.seed (w : Worker) : Homes.Facts := w.parameters.map fun (i,v) => (i,.lit v)

def Installs (facts : Point) (args : List Nat) (ws : List CallWindow) (seed : Homes.Facts) :=
  ∀ {s actual parents proc}, Homes.Holds facts.copies.get s →
    prepareCall s args ws = .ok (some (actual,parents)) → Homes.Holds seed (entrySlots proc actual)

private def plain (facts : Point) (args : List Nat) (ws : List CallWindow) (param : Nat × UInt64) :=
  (args[param.1]?).any fun i =>
    ws.all (·.position != param.1) && Homes.original facts.copies.get (.reg i) == .lit param.2

private theorem literal (known : Homes.Holds facts s) (hit : Homes.original facts (.reg i) = .lit v) :
    s[i]! = some (.word v) := by
  have read : readArg s (.reg i) = .ok v := by rw [←(Homes.original_reads known _).1,hit]; rfl
  obtain ⟨x,at_,tag⟩ := Result.bind_ok read
  cases x <;> cases tag
  exact FrameOccupancy.Composition.source_slot at_

private theorem instantiated (w : Worker) (h : w.parameters.all (plain facts args ws)) :
    Installs facts args ws w.seed := by
  intro s actual parents proc known prepared pair mem
  obtain ⟨⟨j,v⟩,member,rfl⟩ := List.mem_map.mp mem
  have yes := List.all_eq_true.mp h _ member
  unfold plain at yes
  dsimp only at yes
  cases hit : args[j]? with
  | none => simp [hit] at yes
  | some i =>
    simp only [hit,Option.any_some,Bool.and_eq_true,beq_iff_eq] at yes
    have noWindow : ∀ window ∈ ws, window.position ≠ j := by simpa using yes.1
    have copied := (prepare_plain prepared noWindow).1
    have valid : j < actual.size := by rw [prepare_size prepared]; exact (List.getElem?_eq_some_iff.mp hit).1
    simp only [Homes.meaning,liveAt,entrySlots,Array.getElem?_append_left valid,copied,
      List.getElem?_toArray,List.getElem?_map,hit,Option.map,literal known yes.2]
    rfl

def Worker.check (w : Worker) (facts : Point) (args : List Nat) (ws : List CallWindow) :
    Option (PLift (Installs facts args ws w.seed)) :=
  if h : w.parameters.all (plain facts args ws) then some ⟨instantiated w h⟩ else none

end Vive.Compiler.Optimization
