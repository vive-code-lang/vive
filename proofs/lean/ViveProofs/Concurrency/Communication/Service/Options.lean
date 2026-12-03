-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Certificate
import ViveProofs.Concurrency.Communication.Turn

/-! A service instruction consults a finite part of its launch
    configuration. Bank refusal tests an exact (bank, epoch) pair.
    Splitting on equality to this pair covers every possible denial. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

abbrev Key := Nat × Nat

inductive Query where
  | fixed
  | branch
  | allocator
  | bank (key : Key)
  | channel
  | transaction
  deriving DecidableEq, Inhabited

def restrict (q : Query) (c : RunOptions) : RunOptions :=
  match q with
  | .fixed => {}
  | .branch => {branch := c.branch}
  | .allocator => {allocation := c.allocation}
  | .bank key => {allocation := c.allocation, deny := if c.deny = some key then some key else none}
  | .channel => {channelIO := c.channelIO}
  | .transaction => {cancel := c.cancel, deliver := c.deliver, ack := c.ack}

private def bits := [true,false]

private def samples : Query → List RunOptions
  | .fixed => [{}]
  | .branch => bits.map fun b => {branch := b}
  | .allocator => bits.map fun b => {allocation := b}
  | .bank key => bits.flatMap fun b => [{allocation := b},{allocation := b, deny := some key}]
  | .channel => bits.map fun b => {channelIO := b}
  | .transaction => bits.flatMap fun cancel => bits.flatMap fun deliver => bits.map fun ack => {cancel,deliver,ack}

private theorem bit (x : Bool) : x ∈ bits := by cases x <;> simp [bits]

private theorem sampled (q : Query) (c : RunOptions) : restrict q c ∈ samples q := by
  cases q
  · exact List.mem_cons_self
  · exact List.mem_map.mpr ⟨_,bit c.branch,rfl⟩
  · exact List.mem_map.mpr ⟨_,bit c.allocation,rfl⟩
  · apply List.mem_flatMap.mpr
    refine ⟨_,bit c.allocation,?_⟩
    simp only [restrict]
    split <;> simp
  · exact List.mem_map.mpr ⟨_,bit c.channelIO,rfl⟩
  · exact List.mem_flatMap.mpr ⟨_,bit c.cancel,List.mem_flatMap.mpr ⟨_,bit c.deliver,List.mem_map.mpr ⟨_,bit c.ack,rfl⟩⟩⟩

private theorem idempotent (q : Query) (c : RunOptions) : restrict q (restrict q c) = restrict q c := by
  cases q <;> try rfl
  rename_i key
  by_cases exact_ : c.deny = some key <;> simp [restrict,exact_]

abbrev Assumptions := Query → Option RunOptions
def empty : Assumptions := fun _ => none
def Matches (h : Assumptions) (c : RunOptions) := ∀ q x, h q = some x → restrict q c = x
abbrev Applicable (h : Assumptions) (P : RunOptions → Prop) := ∀ c, Matches h c → P c

private def set (h : Assumptions) (q : Query) (x : RunOptions) (k : Query) := if k = q then some x else h k

private theorem Matches.set (valid : Matches h c) (q : Query) : Matches (set h q (restrict q c)) c := by
  intro k x seen
  by_cases hit : k = q
  · subst k; simpa [Service.set] using seen
  · exact valid _ _ (by simpa [Service.set,hit] using seen)

private theorem same (eq : restrict q c = x) : restrict q c = restrict q x := by rw [←eq,idempotent]

def branch (h : Assumptions) (q : Query)
    (cont : (x : RunOptions) → (new : Assumptions) →
      Applicable new (fun c => restrict q c = restrict q x) → Result (PLift (Applicable new P))) :
    Result (PLift (Applicable h P)) :=
  if fixed : q = .fixed then cont {} h (by cases fixed; exact fun _ _ => rfl)
  else match hit : h q with
    | some x => cont x h (fun _ ok => same (ok q x hit))
    | none => do
      let items ← Ownership.Arena.each (P := fun x => Applicable (set h q x) P) (fun x =>
        cont x (set h q x) (fun _ fits => same (fits q x (by simp [set])))) (samples q)
      return ⟨fun c fits => items.down _ (sampled q c) c (fits.set q)⟩

theorem Applicable.start (valid : Applicable empty P) : ∀ cfg, P cfg := fun cfg => valid cfg (by simp [Matches,empty])

end ViveProofs.Concurrency.Communication.Service
