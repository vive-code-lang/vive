-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Captured
import Vive.Compiler.Correspondence.Framed.WindowSyntax

/-! A byte-window coordinate has a lexical entry and an evaluated
    value before any staging copy. If a later use reuses an earlier
    snapshot, the value must still agree at its own evaluation. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Core Reference
open Frame (Lifetime)
open Frame.Order (Projected Visit Event)
open Frame.Lifetime (content)

structure Snapshot where
  first : Nat
  ready : Nat
  copied : Nat
  value : Arg
  saved : Arg
  deriving Inhabited, DecidableEq

def Coordinate.direct? (c : Coordinate) := match c.expr with
  | .literal _ w => some (toString w)
  | e => c.scope.word? e

def Coordinate.resolve (c : Coordinate) (s : Frame.Script) : Result Snapshot := do
  return ⟨← Capture.lookup s c.first,← Capture.lookup s c.ready,← Capture.lookup s c.copied,
    ← Capture.operand s c.value,← Capture.operand s c.saved⟩

theorem Coordinate.resolved {c : Coordinate} (h : c.resolve s = .ok x) :
    Capture.lookup s c.first = .ok x.first ∧ Capture.lookup s c.ready = .ok x.ready ∧
      Capture.lookup s c.copied = .ok x.copied ∧ Capture.operand s c.value = .ok x.value ∧
      Capture.operand s c.saved = .ok x.saved := by
  obtain ⟨_,first,rest⟩ := Result.bind_ok h
  obtain ⟨_,ready,rest⟩ := Result.bind_ok rest
  obtain ⟨_,copied,rest⟩ := Result.bind_ok rest
  obtain ⟨_,value,rest⟩ := Result.bind_ok rest
  obtain ⟨_,saved,eq⟩ := Result.bind_ok rest
  cases eq
  exact ⟨first,ready,copied,value,saved⟩

abbrev Coordinate.Known (x : Coordinate) (s : Frame.Script) (v : Snapshot) :=
  x.resolve s = .ok v ∧ x.direct?.all (· == x.value) = true

theorem Coordinate.Known.original {x : Coordinate} (h : x.Known s v) (direct : x.direct? = some name) :
    Capture.operand s name = .ok v.value := by
  have same : name = x.value := by simpa [direct] using h.2
  exact same.symm ▸ (Coordinate.resolved h.1).2.2.2.1

private def asWord : Reference.Value → Result UInt64
  | .word x => pure x
  | _ => throw "reference: expected word"

private theorem word_value (s : Slots) (x : Arg) : readArg s x = (content s x >>= asWord) := by
  cases x with
  | lit n => rfl
  | reg i =>
    unfold readArg content asWord
    rfl

namespace Snapshot
variable {p : Frame.Order.Program} {q : CheckedProc} {x y : Snapshot} {initial out : Slots}

/-- Control must pass the beginning of this coordinate to reach its
    consumer. The initial point requires no particular data value. -/
def entry (x : Snapshot) (last : Nat) : Lifetime := ⟨.lit 0,.lit 0,x.first,last⟩
def prior (x : Snapshot) : Lifetime := ⟨x.value,x.saved,x.copied,x.ready⟩
def still (x : Snapshot) : Lifetime := ⟨x.value,x.value,x.copied,x.ready⟩
def deliver (x : Snapshot) (last : Nat) : Lifetime :=
  ⟨if x.copied = x.ready then x.value else x.saved,x.saved,x.ready,last⟩

abbrev Valid (x : Snapshot) (p : Frame.Order.Program) (q : CheckedProc) (last : Nat) :=
  x.first ≤ x.ready ∧ (x.entry last).Available p q ∧ (x.deliver last).Available p q ∧
    (x.copied = x.ready ∨ x.prior.Available p q ∧ x.still.Available p q)

instance : Decidable (x.Valid p q last) := by unfold Valid; infer_instance

private theorem saved_at {r : Lifetime} (ok : r.Available p q)
    (mark : Capture.Record p q policy initial out events r.stop seen) :
    Projected p q policy initial r.start (seen r.start).slots (seen r.start).events ∧
      (seen r.start).events <+: events ∧ content out r.saved = content (seen r.start).slots r.source := by
  obtain ⟨past,pref,eq⟩ := mark.at_ _ ok.point ⟨ok.le,Nat.le_refl _⟩
  change r.point.value r.stop out = r.point.value r.start (seen r.start).slots at eq
  rw [ok.atLast,r.atFirst] at eq
  exact ⟨past,pref,eq⟩

def Reads (x : Snapshot) (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy)
    (initial out : Slots) (events : List Event) (seen : Nat → Visit) :=
  Projected p q policy initial x.first (seen x.first).slots (seen x.first).events ∧
  Projected p q policy initial x.ready (seen x.ready).slots (seen x.ready).events ∧
    (seen x.first).events <+: (seen x.ready).events ∧ (seen x.ready).events <+: events ∧
    readArg out x.saved = readArg (seen x.ready).slots x.value

theorem Valid.ordered (a : x.Valid p q last) (b : y.Valid p q last)
    (pts : Capture.Record p q policy initial out events last seen) (le : x.ready ≤ y.first) :
    (seen x.ready).events <+: (seen y.first).events :=
  pts.ordered _ _ a.2.2.1.point b.2.1.point ⟨a.2.2.1.le,Nat.le_refl _⟩ ⟨b.2.1.le,Nat.le_refl _⟩ le

theorem Valid.read (v : x.Valid p q last) (width : initial.size = q.decl.slots.length)
    (pts : Capture.Record p q policy initial out events last seen) : x.Reads p q policy initial out events seen := by
  obtain ⟨le,start,curr,source⟩ := v
  obtain ⟨first,_,_⟩ := saved_at start pts
  obtain ⟨ready,pref,eq⟩ := saved_at curr pts
  have order := pts.ordered _ _ start.point curr.point ⟨start.le,Nat.le_refl _⟩ ⟨curr.le,Nat.le_refl _⟩ le
  refine ⟨first,ready,order,pref,?_⟩
  have value : content out x.saved = content (seen x.ready).slots x.value := by
    by_cases same : x.copied = x.ready
    · simpa [deliver,same] using eq
    · obtain ⟨prior_,still_⟩ := source.resolve_left same
      obtain ⟨observed,reading⟩ := ready.points
      rw [width] at reading
      have pv := (saved_at prior_ reading).2.2
      have cv := (saved_at still_ reading).2.2
      simp only [deliver,if_neg same] at eq
      exact eq.trans (pv.trans cv.symm)
  rw [word_value,word_value,value]

end Snapshot
end Vive.Compiler.Correspondence.Framed.Windows
