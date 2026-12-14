-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Model
import Vive.Core.Reference.Library.WordMap.Rehash.Loop
import Vive.Core.Reference.Library.Adapter.Structure

/-! Partition writes by the resident, spare-slot and growth paths. The
    facts for each path come from the actual input and allocator policy. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Write

open Adapter

inductive Case where | hit | free | exhausted | denied | grown
  deriving DecidableEq
def Case.all : List Case := [.hit,.free,.exhausted,.denied,.grown]
theorem Case.all_cases (s : Case) : s ∈ Case.all := by cases s <;> decide

def Case.grows : Case → Bool | .hit | .free => false | _ => true
def Case.moves : Case → Bool | .denied | .grown => true | _ => false
def Case.ok : Case → Bool | .denied | .exhausted => false | _ => true
def Case.writes (s : Case) (q : Operation) := s.ok && (s != .hit || q == .upsert)

variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def Request.target (r : Request K) := r.chosen.getD Capacity.largest
def Request.next (r : Request K) := r.allocation.table
def Request.units (r : Request K) :=
  let work := if r.found || r.spare then 0 else Rehash.work r.table.width r.table.len r.target
  max r.work (max work (r.next.depth r.key))

structure Sample (s : Case) (K : Type := UInt64) [KeyForm K] [DecidableEq K] [QueryKey K] where
  r : Request K
  found : r.found = (s == .hit)
  space : s ≠ .hit → r.spare = (s == .free)
  choice : s.grows → r.chosen.isSome = s.moves
  ok : r.allocation.ok = s.ok
  stayed : s.moves = false → r.next = r.table ∧ r.allocation.mem = r.mem

theorem Sample.covers (r : Request K) : ∃ (s : Case) (x : Sample s K), x.r = r := by
  cases h : r.found with
  | true =>
    have a := r.local_ (.inl h)
    exact ⟨.hit,⟨r,h,by simp,by simp [Case.grows],by rw [a]; rfl,by simp [Request.next,a]⟩,rfl⟩
  | false =>
    cases spare : r.spare with
    | true =>
      have a := r.local_ (.inr spare)
      exact ⟨.free,⟨r,h,fun _ => spare,by simp [Case.grows],by rw [a]; rfl,by simp [Request.next,a]⟩,rfl⟩
    | false =>
      cases choice : r.chosen with
      | none =>
        have a : r.allocation = ⟨false,r.table,r.mem⟩ := by
          simp [Request.allocation,Request.planned,h,choice,Rehash.attempt]
        exact ⟨.exhausted,⟨r,h,fun _ => spare,fun _ => by rw [choice]; rfl,by rw [a]; rfl,by simp [Request.next,a]⟩,rfl⟩
      | some _ =>
        have c : r.chosen.isSome = true := by rw [choice]; rfl
        cases b : r.allocation.ok
        · exact ⟨.denied,⟨r,h,fun _ => spare,fun _ => c,b,by simp [Case.moves]⟩,rfl⟩
        · exact ⟨.grown,⟨r,h,fun _ => spare,fun _ => c,b,by simp [Case.moves]⟩,rfl⟩

theorem Sample.resident (x : Sample .hit K) : x.r.table.get x.r.key = some x.r.old := by
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp (show (x.r.table.get x.r.key).isSome from x.found)
  rw [Request.old,h]; rfl

theorem Sample.miss (x : Sample s K) (no : s ≠ .hit) : x.r.table.get x.r.key = none := by
  have e := x.found
  unfold Request.found at e
  cases g : x.r.table.get x.r.key
  · rfl
  · simp [g] at e
    exact (no e).elim

theorem Sample.resizing (x : Sample s K) (chosen : s.moves) :
    Layout x.r.target ∧ x.r.table.len ≤ room x.r.target ∧
    x.r.allocation = Rehash.resize x.r.table x.r.target x.r.policy x.r.mem ∧
    Rehash.work x.r.table.width x.r.table.len x.r.target ≤ x.r.units := by
  have ne : s ≠ .hit := by intro e; simp [e,Case.moves] at chosen
  have grow : s.grows := by cases s <;> first | contradiction | rfl
  have f : x.r.found = false := by rw [x.found]; simp [ne]
  have free : x.r.spare = false := by
    rw [x.space ne]
    cases s <;> first | contradiction | rfl
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ((x.choice grow).trans chosen)
  have pick : x.r.planned = some x.r.target := by
    simp [Request.planned,Request.target,f,h]
  obtain ⟨layout,len⟩ := x.r.legal _ pick
  exact ⟨layout,len,by rw [Request.allocation,pick]; rfl,by simp [Request.units,f,free]; omega⟩

theorem Sample.writes (x : Sample s K) (q : Operation) : x.r.writes q = s.writes q := by
  simp only [Request.writes,Case.writes,x.ok,x.found]; rfl

inductive State where | original | resized | written | proposal | resident | query | key
  deriving DecidableEq
inductive Mark where
  | value | old | hash | count | width | quarter | capacity | mask | pos | needed | target | newMask | dest
  deriving DecidableEq

abbrev Frame := Structured Mark State
abbrev Part := Payload Mark State
abbrev Slot := Symbol Mark Part

def reg (v : Mark) : Slot := .word (.ref v)
def store (v : State) : Slot := .object (.atom v)
def mark (s : Case) := if s.moves then Mark.newMask else .mask
def ready (s : Case) := if s.moves then State.resized else .original
def position (s : Case) := if s.moves then Mark.dest else .pos
def mem (s : Case) := if s.moves then 1 else 0
def offered (q : Operation) : Part := if q=.copyOrInsert then .word (.ref .value) else .atom .proposal
def stored (q : Operation) : Part := if q=.copyOrInsert then .word (.ref .old) else .atom .resident
def bucket (q : Operation) : Part := .tuple [.word (.ref .hash),.atom .query,offered q]
def after (s : Case) (q : Operation) :=
  if s=.hit then match q with
    | .insert => 5
    | .upsert => 6
    | .copyOrInsert => 4
    | .tryInsert => 0
  else mem s

namespace Growth
abbrev Pack (K : Type) := (Pair K → Value) → Pair K → List Value
variable (pack : Pack K)

def values (q : Operation) (x : Sample s K) : Env Mark State where
  scalar
    | .value => x.r.value | .old => x.r.old | .hash => KeyForm.hash x.r.key
    | .count => x.r.table.len.toUInt64 | .width => x.r.table.width.toUInt64
    | .quarter => x.r.table.width.toUInt64 >>> 2
    | .capacity => x.r.table.capacity.toUInt64 | .mask => mask x.r.table.width
    | .pos => (x.r.table.cursor x.r.key).toUInt64
    | .needed => x.r.needed.toUInt64 | .target => x.r.target.toUInt64
    | .newMask => mask x.r.next.width | .dest => (x.r.next.cursor x.r.key).toUInt64
  object
    | .query => KeyForm.stored x.r.query | .key => KeyForm.stored x.r.key
    | .original => x.r.table.backing (pack (x.r.contents q))
    | .resized => x.r.next.backing (pack (x.r.contents q))
    | .written => x.r.written.backing (pack (x.r.contents q))
    | .proposal => x.r.proposal q
    | .resident => x.r.resident q
  policy := x.r.policy
  memory
    | 0 => x.r.mem
    | 2 => release (x.r.proposal q) x.r.mem
    | 3 => release (x.r.resident q) x.r.mem
    | 4 => release (KeyForm.stored x.r.query) x.r.mem
    | 5 => release (KeyForm.stored x.r.query) (release (x.r.proposal q) x.r.mem)
    | 6 => release (KeyForm.stored x.r.query) (release (x.r.resident q) x.r.mem)
    | _ => x.r.allocation.mem
  units := x.r.units

abbrev env (q : Operation) (x : Sample s K) := (values pack q x).structured

end Growth

abbrev values (q : Operation) (x : Sample s K) := Growth.values binding q x
abbrev env (q : Operation) (x : Sample s K) := (values q x).structured

end Write

end Vive.Core.Reference.Library.WordMap
