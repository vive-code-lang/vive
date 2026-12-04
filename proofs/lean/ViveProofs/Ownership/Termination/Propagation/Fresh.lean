-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Scalar

/-!
# Fresh allocations and empty releases

Successful allocations establish empty sparse or dense
storage, or a zero-initialized word owner. The model omits
allocation identities, and therefore works at every initial
memory. The size limit bounds the proposed abstract arrays.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

inductive Storage where | buffer | owner | cells

def Storage.op (i : Nat) (a : Arg) : Storage → Op
  | .buffer => .init i a
  | .owner => .alloc i a
  | .cells => .sinit i a

def Storage.fact (n : Nat) : Storage → Fact
  | .buffer => .group (.buffer n) #[]
  | .owner => .group .storage (Array.replicate n (.word 0))
  | .cells => .group (.cells 0) (Array.replicate n .vacant)

def Storage.value (id n : Nat) : Storage → Value
  | .buffer => .buffer n #[]
  | .owner => .owner id (Array.replicate n 0)
  | .cells => .indexed 0 (Array.replicate n none)

theorem Storage.describes {id : Nat} (storage : Storage) : Holds (storage.fact n) (some (storage.value id n)) := by
  cases storage
  · exact (Fits.unknown #[]).group rfl
  · apply (Fits.replicated (Holds.word (x := 0)) n).group
    simp [members,value,ofWords]
  · exact (Fits.replicated .vacant n).group rfl

theorem Storage.allocated (kind : Storage) (known : argument s a = some v) :
    Ensures s (kind.op i a) (fun out => out.ok → Fits (s.set! i (kind.fact v.toNat)) out.slots) := by
  intro slots policy m out fit raw ok
  cases kind <;>
    obtain ⟨x,r,raw⟩ := Result.bind_ok raw <;> cases fit.known r known <;>
    cases ask : Reference.request policy m v.toNat
  all_goals
    rename_i bit after_
    simp only [newOwner,ask] at raw
    cases bit <;> cases Except.ok.inj raw <;> try contradiction
  · exact fit.set (Storage.buffer.describes (id := 0)) i
  · exact fit.set (Storage.owner.describes (id := after_.owners)) i
  · exact fit.set (Storage.cells.describes (id := 0)) i

def allocate (kind : Storage) (s : Store) (i : Nat) (a : Arg) : Option (Primitive s (kind.op i a)) := do
  let ⟨n,h⟩ ← (argument s a).attach
  if n.toNat > 1024 then return ← none
  return success s _ (s.set! i (kind.fact n.toNat)) (kind.allocated h)

def occupied : Fact → Option Nat
  | .group (.buffer _) xs => some xs.size
  | .group (.cells n) _ => some n
  | _ => none

theorem occupied_buffer (h : Holds f (some (.buffer cap vs))) (known : occupied f = some n) : vs.size = n := by
  cases f <;> try contradiction
  obtain ⟨rfl,fit⟩ := h.members rfl
  cases Option.some.inj known
  simpa using fit.size.symm

theorem occupied_cells (h : Holds f (some (.indexed n xs))) (known : occupied f = some k) : n = k := by
  cases f <;> try contradiction
  obtain ⟨rfl,_⟩ := h.members rfl
  exact Option.some.inj known

def release (s : Store) (i : Nat) (empty_ : occupied s[i]! = some 0) : Primitive s (.releaseEmpty i) :=
  certain s _ true (s.set! i .vacant) (by
    intro t policy m out fit raw
    obtain ⟨v,read,more⟩ := Result.bind_ok raw
    have vfit := fit.read read
    cases v <;> try contradiction
    case indexed n vs =>
      cases occupied_cells vfit empty_
      cases Except.ok.inj more
      exact ⟨rfl,fit.set .vacant _⟩
    case buffer cap vs =>
      have same := occupied_buffer vfit empty_
      simp only [same] at more
      cases Except.ok.inj more
      exact ⟨rfl,fit.set .vacant _⟩)

def fresh : Reader
  | s,.init i v => allocate .buffer s i v
  | s,.alloc i v => allocate .owner s i v
  | s,.sinit i v => allocate .cells s i v
  | s,.releaseEmpty i => if h : occupied s[i]! = some 0 then some (release s i h) else none
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
