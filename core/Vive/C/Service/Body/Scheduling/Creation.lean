-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Selectors

/-!
# Choices of a lane and pthread creation outcome

A schedule supplies a thread index and an independent creation
result at each turn. The search can keep the result fixed or cover
both. Packing a pair in one index lets both searches use the same
frontier and budget. Fairness applies to the lane projection.
-/
namespace Vive.C.Service.Body.Scheduling

inductive Starts where
  | fixed (value : Bool)
  | either
  deriving DecidableEq, Repr

instance : Coe Bool Starts where coe := .fixed

def Starts.select (how : Starts) (i : Nat) :=
  match how with
  | .fixed b => (i,b)
  | .either => (i / 2,i % 2 == 0)

def packed (p : Nat × Bool) := 2 * p.1 + (if p.2 then 0 else 1)

@[simp] theorem unpack (p : Nat × Bool) : Starts.either.select (packed p) = p := by
  obtain ⟨lane,b⟩ := p
  cases b <;> simp [Starts.select,packed,Nat.add_mod] <;> omega

def Starts.lanes (how : Starts) (ticks : Nat → Nat) (i : Nat) := (how.select (ticks i)).1

@[simp] theorem lanes_fixed : (Starts.fixed b).lanes ticks = ticks := rfl

@[simp] theorem lanes_either (pick : Nat → Nat × Bool) :
    Starts.either.lanes (packed ∘ pick) = Prod.fst ∘ pick := by funext i; simp [Starts.lanes]

def Starts.indices (how : Starts) (t : Task) :=
  match how with
  | .fixed _ => t.selectors
  | .either => t.selectors.flatMap fun i => [packed (i,true),packed (i,false)]

private theorem allowed {t : Task} (mem : k ∈ t.selectors) (b : Bool) : packed (k,b) ∈ Starts.either.indices t :=
  List.mem_flatMap.mpr ⟨k,mem,by cases b <;> simp⟩

def look (defs : Definitions) (how : Starts) (s : State) (tick : Nat) :=
  let choice := how.select tick
  visit defs choice.1 choice.2 s.2 s.1

theorem selection (how : Starts) (s : State) (i : Nat) :
    ∃ k ∈ how.indices s.1, look defs how s k = look defs how s i := by
  cases how with
  | fixed b => exact representative (defs := defs) (started := b) (w := s.2) s.1 i
  | either =>
    let j := (Starts.either.select i).1
    let b := (Starts.either.select i).2
    obtain ⟨k,mem,seen⟩ := representative (defs := defs) (started := b) (w := s.2) s.1 j
    refine ⟨packed (k,b),allowed mem b,?_⟩
    simpa only [look,unpack] using seen

end Vive.C.Service.Body.Scheduling
