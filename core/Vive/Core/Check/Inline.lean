-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! Assign levels to inline layouts. A declaration suspends when its
    size depends on a missing provider. At the end of the round, newly
    issued parameter flags wake only their suspended callers. -/
namespace Vive.Core.Check.Inline

abbrev Known := Std.HashMap String (List Bool)

mutual
  /-- Determine which type parameters contribute to a field's inline
      layout. An unknown nominal header suspends its caller. -/
  def params (known : Known) : Ty → Result (List String)
    | .var n => .ok [n]
    | .named name ts =>
      match known[name]? with
      | none => .error name
      | some selected => arguments known ts selected
    | .array _ t | .arrayPrefix _ t | .ref t | .slice t => params known t
    | _ => .ok []
  termination_by t => sizeOf t

  def arguments (known : Known) : List Ty → List Bool → Result (List String)
    | t :: ts, true :: flags => do
      let first ← params known t
      return first ++ (← arguments known ts flags)
    | _ :: ts, false :: flags => arguments known ts flags
    | _, _ => .ok []
  termination_by ts _ => sizeOf ts
end

def inspect (known : Known) (r : Record) : Result (List Bool) := do
  let fields ← r.fields.mapM (params known ·.ty)
  let used := Std.HashSet.ofList fields.flatten
  return r.params.map used.contains

abbrev Waiting (n : Nat) := Std.HashMap String (List (Fin n))

structure State (n : Nat) where
  pending : Array (Fin n)
  known : Known := {}
  waiting : Waiting n := {}
  rank : Array Nat
  level : Nat := 0
  deriving Inhabited

def initial (n : Nat) : State n := {pending := Array.ofFn id, rank := Array.replicate n 0}

structure Batch (n : Nat) where
  ready : Array (Fin n × List Bool) := #[]
  waiting : Waiting n
  rank : Array Nat

def delay (w : Waiting n) (s : String) (i : Fin n) := w.alter s fun ws => some (i :: ws.getD [])

@[inline] def scan (rows : Array Record) (known : Known) (level : Nat) (b : Batch rows.size) (i : Fin rows.size) :=
  match inspect known rows[i] with
  | .error n => {b with waiting := delay b.waiting n i}
  | .ok shape => {b with ready := b.ready.push (i,shape),rank := b.rank.set! i level}

/-- All readers at one level see the same known shapes. -/
@[inline] def batch (rows : Array Record) (s : State rows.size) :=
  s.pending.foldl (scan rows s.known s.level) {waiting := s.waiting,rank := s.rank}

@[inline] def wake (rows : Array Record) (s : State rows.size) (item : Fin rows.size × List Bool) :=
  let name := rows[item.1].name
  {s with
    known := s.known.insert name item.2
    pending := s.pending ++ s.waiting.getD name []
    waiting := s.waiting.erase name}

/-- Install the ready rows in discovery order and wake their
    suspended callers at the next level. -/
@[inline] def next (rows : Array Record) (s : State rows.size) :=
  let b := batch rows s
  b.ready.foldl (wake rows) {pending := #[],known := s.known,waiting := b.waiting,rank := b.rank,level := s.level+1}

def walk (rows : Array Record) (s : State rows.size) : State rows.size :=
  if s.pending.isEmpty then s else walk rows (next rows s)
partial_fixpoint

def levels (records : List Record) : Result (Array Nat) := do
  let rows := records.toArray
  let out := walk rows (initial rows.size)
  unless out.known.size == rows.size do
    let blocked := records.filter fun r => !out.known.contains r.name
    throw s!"cyclic record layout: {String.intercalate ", " (blocked.map (·.name))}"
  return out.rank

end Vive.Core.Check.Inline
