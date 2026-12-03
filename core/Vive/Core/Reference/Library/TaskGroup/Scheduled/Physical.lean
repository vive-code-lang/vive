-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Transfers

/-! The linearized effects of the task methods on the shared
    queue, cancellation registry and destination arena. A
    driver can carry additional state through waits and
    replies outside these projections. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Claim (Request)
open Dialogue (Method)
open Lane (Handles)
open Vive.Memory (Interleave)
open Interleaving.CallTree (Flow Change portable)
open Interleaving.Hosted (Driver)
open Provider.Shared (install)
open SharedCell (full)

def storeArena (m : Memory) (pool : Nat) (cells : Claim.Cells) := {m with arenas := m.arenas.insert pool cells}
def writable (m : Memory) (pool : Nat) (i : UInt64) := Destination.claim? m.arenas[pool]! i.toNat


inductive Update : Memory → Store → Mark → Memory → Store → Prop
  | acquire {h : Store} (has : h.bank key_ = .ready ty (full jobs)) :
    Update m h (.acquired key_ jobs) m {h with bank := install h.bank key_ (.held ty)}
  | malformed {h : Store} (has : h.bank key_ = .ready ty desc) (bad : readFull (some desc) = none) :
    Update m h (.malformed key_) m {h with bank := install h.bank key_ (.held ty)}
  | unlock {h : Store} (has : h.bank key_ = .held ty) :
    Update m h (.returned key_ jobs) m {h with bank := install h.bank key_ (.ready ty (full jobs))}
  | retain : Update m h (.retain key_) m {h with shares := writeCount h.shares key_ (h.shares key_ + 1)}
  | release : Update m h (.release key_) m {h with shares := writeCount h.shares key_ (h.shares key_ - 1)}
  | atomic {h : Store} (act : Cancellation.Change h.tokens event registry) : Update m h (.atomic event) m {h with tokens := registry}
  | claim (got : writable m pool i = some cells) : Update m h (.claim pool i true) (storeArena m pool cells) h
  | deny (no : writable m pool i = none) : Update m h (.claim pool i false) m h
  | fill : Update m h (.fill pool i v) (Lane.settle m pool i v) h
  | other : Update m h .other n k

inductive Effects : Memory → Store → List Mark → Memory → Store → Prop
  | nil : Effects m h [] m h
  | step (change : Update m h x mem mid) (tail : Effects mem mid xs n k) : Effects m h (x::xs) n k

theorem Effects.append (one : Effects m h xs t k) (two : Effects t k ys n z) : Effects m h (xs ++ ys) n z := by
  induction one with
  | nil => exact two
  | step h _ ih => exact .step h (ih two)

/-- At each completed raw synchronization operation, the provider
    changes its projected cell according to the observed symbol
    and the actual arguments and outputs. Unsuccessful lock and
    unlock attempts preserve both projections. -/
structure ProviderEffects (d : Driver σ) (load : σ → Store) : Prop where
  wait : ∀ {decl args m h k}, d decl args m h = .ok (none,k) → load k = load h
  reply : ∀ {decl args m h out k}, d decl args m h = .ok (some out,k) →
    Effects m (load h) (observe.answer decl args m out) out.mem (load k)

private theorem pure_ (data : portable op) (act : Change policy decl slots m op out) : out.mem = m := by
  have eq := act.portable (n := m) data
  cases act with
  | value raw => exact congrArg Effect.mem (Except.ok.inj (raw.symm.trans eq))
  | denied _ => rfl
  | scheduled seen _ => cases seen <;> contradiction

private theorem gate (act : Change policy decl slots m .joinStart out) : out.mem = m := by
  cases act with
  | value raw => cases raw; rfl
  | denied _ => rfl
  | scheduled _ update => cases update; rfl

private theorem claim (ran : Change policy decl s m (.destination (.claim dst view index)) out) :
    Effects m h (instruction (.destination (.claim dst view index)) s out) out.mem h := by
  obtain ⟨pool,id_,r⟩ := Result.bind_ok ran.destination
  obtain ⟨i,pos,r⟩ := Result.bind_ok r
  change Reference.arena s view = .ok pool at id_
  change readArg s index = .ok i at pos
  simp only [instruction,portable,Bool.false_eq_true,↓reduceIte,id_,pos]
  split at r
  · rename_i cells got
    cases r
    exact .step (.claim got) .nil
  · rename_i denied
    cases r
    have no : writable m pool i = none := by
      cases eq : writable m pool i with
      | none => rfl
      | some cells => exact (denied cells eq).elim
    exact .step (.deny no) .nil

private theorem fill (ran : Change policy decl s m (.destination (.fill view ticket item)) out) :
    Effects m h (instruction (.destination (.fill view ticket item)) s out) out.mem h := by
  obtain ⟨pool,id_,r⟩ := Result.bind_ok ran.destination
  obtain ⟨i,pos,r⟩ := Result.bind_ok r
  obtain ⟨v,val,r⟩ := Result.bind_ok r
  change Reference.arena s view = .ok pool at id_
  change readArg s (.reg ticket) = .ok i at pos
  change liveAt s item = .ok v at val
  cases r
  simp only [instruction,portable,Bool.false_eq_true,↓reduceIte,id_,pos,val]
  exact .step .fill .nil

private theorem discard (ran : Change policy decl s m (.drop i) out) :
    Effects m h (instruction (.drop i) s out) out.mem h := by
  cases has : readArg s (.reg i) with
  | ok w =>
    obtain ⟨rfl,quiet_⟩ := dropWord has ran
    rw [quiet_]; exact .nil
  | error _ => simp only [instruction,portable,has]; exact .step .other .nil

theorem effectOf (ran : Change policy decl s m op out) :
    Effects m h (instruction op s out) out.mem h := by
  by_cases data : portable op
  · simp only [instruction,data,↓reduceIte,pure_ data ran]
    exact .nil
  cases op <;> first | contradiction | exact .step .other .nil | exact discard ran | skip
  · rename_i d; cases d <;> first | exact .step .other .nil | exact claim ran | exact fill ran
  · rw [gate ran]; exact .nil

theorem effects {h : σ} {d : Driver σ} (provided : ProviderEffects d load) (run_ : Flow observe d p policy m h xs n k) :
    Effects m (load h) xs n (load k) := by
  induction run_ with
  | nil => exact .nil
  | op act tail ih => exact (effectOf act).append ih
  | wait _ _ reply _ ih => rwa [provided.wait reply] at ih
  | reply _ _ reply _ ih => exact (provided.reply reply).append ih

end Vive.Core.Reference.Library.TaskGroup.Scheduled
