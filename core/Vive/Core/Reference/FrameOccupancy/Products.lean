-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Facts

namespace Vive.Core.Reference.FrameOccupancy.Composition

def CanPack (records : List Record) (a : Facts) (src : List Nat) (ts : List Ty) :=
  src.length = ts.length ∧ ∀ p ∈ src.zip ts, a[p.1]!.fits (layout records p.2)

instance (records a src ts) : Decidable (CanPack records a src ts) := by
  unfold CanPack; infer_instance

theorem Matches.packed (seen : Matches records args a s)
    (fits : CanPack records a src ts) (read : src.mapM (liveAt s) = .ok vs) :
    Shaped records (.product ts) (.record vs) := by
  induction src generalizing ts vs with
  | nil =>
    cases ts <;> cases read
    · exact .product rfl (by simp)
    · simp [CanPack] at fits
  | cons i rest ih =>
    cases ts with
    | nil => simp [CanPack] at fits
    | cons t ts =>
      rw [List.mapM_cons] at read
      obtain ⟨v,hv,more⟩ := Result.bind_ok read
      obtain ⟨tail,rest,done⟩ := Result.bind_ok more
      cases done
      have head := (seen.slot i)
      obtain ⟨_,same,item⟩ := Fact.shaped head (fits.2 (i,t) (by simp))
      cases Option.some.inj (same.symm.trans (source_slot hv))
      obtain ⟨length,others⟩ := ih ⟨by simpa using fits.1,fun p h => fits.2 p (.tail _ h)⟩ rest
      rename_i length others
      refine .product (by simp [length]) ?_
      intro u x hit
      rcases List.mem_cons.mp hit with first | later
      · cases first; exact item
      · exact others u x later

def unpack (records : List Record) (a : Facts) (fields : List Nat) (ts : List Ty) :=
  (fields.zip ts).foldl (fun row (i,t) => row.set! i (Fact.store (layout records t))) a

theorem Matches.unpack (seen : Matches records args a s) (dst : List Nat)
    (shape : Shaped records (.product ts) (.record vs)) :
    Matches records args (unpack records a dst ts) ((dst.zip vs).foldl (fun frame (i,v) => frame.set! i (some v)) s) := by
  induction dst generalizing a s ts vs with
  | nil => exact seen
  | cons i dst ih =>
    cases shape with
    | product size each =>
      cases ts <;> cases vs <;> simp only [List.length_cons,List.length_nil,Nat.succ.injEq] at size
      · exact seen
      · contradiction
      · contradiction
      · rename_i t ts v vs
        have head := each t v (.head _)
        exact ih (seen.put i (Fact.stored head)) (.product size (fun t v h => each t v (.tail _ h)))

def aggregate (records : List Record) (a : Facts) (typed : Nat → Layout) : Op → Option Edges
  | .pack dst fields => do
    let .product ts := typed dst | none
    if CanPack records a fields ts then return {yes := (clear a fields).set! dst (.data (.product ts))}
    none
  | .unpack src fields => do
    let .data (.product ts) := a[src]! | none
    if fields.length = ts.length then return {yes := unpack records (a.set! src .vacant) fields ts}
    none
  | .inject dst tag fields => do
    let .choice tags := typed dst | none
    let ts ← tags[tag.toUInt64.toNat]?
    if CanPack records a fields ts then return {yes := (clear a fields).set! dst (.data (.choice tags))}
    none
  | .caseOf src tag fields false => do
    let .data (.choice tags) := a[src]! | none
    let ts ← tags[tag]?
    if fields.length = ts.length then return ⟨unpack records (a.set! src .vacant) fields ts,some a⟩
    none
  | _ => none

private theorem at_value (held : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,← CallInventory.value_eq_join,held]

theorem aggregate_sound (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : aggregate records a typed op = some edges) :
    edges.observed records args out := by
  cases op <;> try contradiction
  case pack dst fields =>
    simp only [aggregate] at known
    split at known <;> try contradiction
    split at known <;> cases known
    obtain ⟨vs,read,done⟩ := Result.bind_ok ran
    cases done
    exact (seen.clear fields).put dst (Fact.stored (seen.packed ‹_› read))
  case unpack src fields =>
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i ts shape
    split at known <;> cases known
    have srcVal := seen.slot src
    rw [shape] at srcVal
    obtain ⟨v,here,ok⟩ := srcVal
    cases ok with
    | product size each =>
      obtain ⟨x,read,done⟩ := Result.bind_ok ran
      cases Option.some.inj ((source_slot read).symm.trans here)
      cases done
      exact (seen.put src (f := .vacant) rfl).unpack fields (.product size each)
  case inject dst tag fields =>
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i tags shape
    cases member : tags[tag.toUInt64.toNat]? <;> simp only [member,bind,Option.bind] at known
    · contradiction
    split at known <;> cases known
    obtain ⟨vs,read,done⟩ := Result.bind_ok ran
    cases done
    exact (seen.clear fields).put dst (Fact.stored (.choice member (seen.packed ‹_› read)))
  case caseOf src tag fields borrowed =>
    cases borrowed <;> try contradiction
    simp only [aggregate] at known
    split at known <;> try contradiction
    rename_i tags shape
    cases member : tags[tag]? <;> simp only [member,bind,Option.bind] at known
    · contradiction
    split at known <;> cases known
    have srcVal := seen.slot src
    rw [shape] at srcVal
    obtain ⟨v,here,ok⟩ := srcVal
    cases ok with
    | choice alt body =>
      obtain ⟨pair,read,done⟩ := Result.bind_ok ran
      obtain ⟨_,used,rest⟩ := Result.bind_ok read
      rw [at_value here] at used
      cases used
      cases rest
      dsimp only at done
      split at done <;> cases done
      · exact ⟨_,rfl,seen⟩
      · rename_i same
        have eq : _ = tag := beq_iff_eq.mp (by simpa using same)
        rw [eq,member] at alt
        cases alt
        exact (seen.put src (f := .vacant) rfl).unpack fields body

end Vive.Core.Reference.FrameOccupancy.Composition
