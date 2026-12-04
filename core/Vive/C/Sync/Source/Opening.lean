-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Ready
import Vive.C.Sync.Native.Executions

/-! Prepare the physical opening events, recording both allocation choices and all reference changes. The allocator’s obligation applies to the first request and, on success, the second request at its actual post-state. Failing the latter frees the first allocation. -/
namespace Vive.C.Sync.Source

open Runtime (State Choices Installed)
open Atomic (Heap put)
open Joined (created cloned dropped Config)
open Native (Keys Recipe notes Fresh)
variable {lib : Installed text} {e : Choices} {h k : State} {base : Heap} {x : Keys} {cfg : Config}

def choice (e : Choices) (h : State) (n : UInt64) :=
  (e Atomic.Op.create.symbol (Atomic.Request.create n none).args h).key

def fits (h : State) (pick : Option UInt64) := ∀ id, pick = some id → h.words id = none ∧ id ≠ 0

def Admissible (lib : Installed text) (e : Choices) (h : State) (seed : UInt64) :=
  fits h (choice e h 0) ∧ ∀ key next, Received lib e h (created 0 (some key)) next → fits next (choice e next seed)

inductive Allocation (base : Heap) where
  | denied
  | undone (token : UInt64) (fresh : base token = none) (nonzero : token ≠ 0)
  | acquired (keys : Keys) (fresh : Fresh base keys) (token : keys.token ≠ 0) (count : keys.count ≠ 0)

def Allocation.keys : Allocation base → Keys
  | .denied => ⟨0,0⟩
  | .undone t .. => ⟨t,0⟩
  | .acquired x .. => x

def Allocation.list (seed : UInt64) : Allocation base → List Recipe
  | .denied => Recipe.denial
  | .undone .. => Recipe.undo seed
  | .acquired .. => Recipe.opening seed

def Allocation.post (cfg : Config) (seed : UInt64) : Allocation base → Heap
  | .acquired x .. => Native.initial x cfg base seed
  | _ => base

def Started (lib : Installed text) (e : Choices) (h : State) (cfg : Config) (seed : UInt64) (a : Allocation h.words) :=
  ∃ k, Events lib e h (notes a.keys (a.list seed)) k ∧ k.words = a.post cfg seed

theorem denied (choose : choice e h n = none) :
    ∃ k, Received lib e h (created n none) k ∧ k.words = h.words :=
  receive lib (n := created n none) choose.symm .declined (Native.failed _)

theorem issued (fresh : h.words t = none) (positive : t ≠ 0) (pick : choice e h n = some t) :
    ∃ k, Received lib e h (created n (some t)) k ∧ k.words = put h.words t (some ⟨1,n⟩) :=
  receive lib (n := created n (some t)) pick.symm (.create fresh positive) (Native.create _ _)

theorem copied (held : h.words t = some ⟨1,n⟩) :
    ∃ k, Received lib e h (cloned t) k ∧ k.words = put h.words t (some ⟨2,n⟩) :=
  receive lib (n := cloned t) True.intro (.clone held (by change 1+1 < 2^64; decide)) (Native.add held)

theorem failure (pick : choice e h 0 = none) : Started lib e h cfg seed .denied := by
  obtain ⟨k,op,after_⟩ := denied (lib := lib) pick
  exact ⟨k,.next op .nil,after_⟩

theorem undo (free : h.words token = none) (positive : token ≠ 0) (first_ : Received lib e h (created 0 (some token)) k)
    (wrote : k.words = put h.words token (some ⟨1,0⟩)) (pick : choice e k seed = none) :
    Started lib e h cfg seed (.undone token free positive) := by
  obtain ⟨r,no,w⟩ := denied (lib := lib) pick
  have cell : r.words token = some ⟨1,0⟩ := by rw [w,wrote,Joined.at_put]
  obtain ⟨ret,remove,t⟩ := receive (e := e) (h := r) lib (n := dropped token) True.intro (.release cell) (Native.drop cell)
  refine ⟨ret,.next first_ (.next no (.next remove .nil)),?_⟩
  rw [t,w,wrote,Joined.twice,Joined.erase free]; rfl

theorem acquire (free : Fresh h.words x) (tok : x.token ≠ 0) (count : x.count ≠ 0)
    (first_ : Received lib e h (created 0 (some x.token)) k) (wrote : k.words = put h.words x.token (some ⟨1,0⟩))
    (pick : choice e k seed = some x.count) : Started lib e h cfg seed (.acquired x free tok count) := by
  have diff := free.different
  have empty : k.words x.count = none := by rw [wrote,Joined.other diff.symm,free.count]
  obtain ⟨r,second,w⟩ := issued (lib := lib) empty count pick
  have held : r.words x.token = some ⟨1,0⟩ := by rw [w,wrote,Joined.other diff,Joined.at_put]
  obtain ⟨s,left,step₁⟩ := copied (lib := lib) (e := e) held
  have hold : s.words x.count = some ⟨1,seed⟩ := by rw [step₁,w,Joined.other diff.symm,Joined.at_put]
  obtain ⟨ret,right,step₂⟩ := copied (lib := lib) (e := e) hold
  refine ⟨ret,.next first_ (.next second (.next left (.next right .nil))),?_⟩
  rw [step₂,step₁,w,wrote,Joined.prior _ diff,Joined.twice]; rfl

theorem Admissible.starts (allowed : Admissible lib e h seed) (cfg : Config) :
    ∃ a, Started lib e h cfg seed a := by
  cases pick : choice e h 0 with
  | none => exact ⟨.denied,failure pick⟩
  | some t =>
    obtain ⟨free,pos⟩ := allowed.1 t pick
    obtain ⟨k,first_,init⟩ := issued (lib := lib) free pos pick
    cases next_ : choice e k seed with
    | none => exact ⟨_,undo free pos first_ init next_⟩
    | some c =>
      obtain ⟨cell,valid⟩ := allowed.2 t k first_ c next_
      rw [init] at cell
      have diff : t ≠ c := fun eq => by subst c; rw [Joined.at_put] at cell; cases cell
      rw [Joined.other diff.symm] at cell
      exact ⟨_,acquire (x := ⟨t,c⟩) ⟨free,cell,diff⟩ pos valid first_ init next_⟩

end Vive.C.Sync.Source
