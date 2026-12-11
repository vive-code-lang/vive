-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Record
import Vive.Core.Result
import Std.Data.HashMap.Lemmas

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

/-- Follow the first missing inline provider of each record. Removing the
    key on each visit lets us find the cycle within the trail. -/
private def cyclePath (edges : Std.HashMap String (Field × String)) (name : String)
    (trail : List (String × Field)) : String :=
  if hit : name ∈ edges then
    let (field,target) := edges[name]
    cyclePath (edges.erase name) target ((name,field)::trail)
  else
    let cycle := trail.reverse.dropWhile (·.1 != name)
    match cycle with
    | [] => s!"unknown record '{name}'"
    | (_,field) :: _ =>
      let links := cycle.map fun (owner,via) => s!"{owner}.{via.name}"
      let reason := s!"cyclic record layout through {String.intercalate " -> " (links ++ [name])}"
      field.location.elim reason fun loc => s!"{loc}: {reason}"
termination_by edges.size
decreasing_by
  rw [Std.HashMap.size_erase,if_pos hit]
  have occupied := Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr ⟨name,hit⟩
  rw [Std.HashMap.isEmpty_eq_size_eq_zero,beq_eq_false_iff_ne] at occupied
  omega

/-- Diagnose a failed layout pass using exactly the inline parameter flags
    from its last round. Omit blocked records that only depend on the cycle. -/
def layoutError (records : List Record) (known : Known) : String :=
  let links := records.filterMap fun r =>
    if known.contains r.name then none
    else r.fields.findSome? fun f =>
      match params known f.ty with
      | .ok _ => none
      | .error need => some (r.name,(f,need))
  match links with
  | [] => "inline layout requires distinct record names"
  | (first,_) :: _ => cyclePath (Std.HashMap.ofList links) first []

def levels (records : List Record) : Result (Array Nat) := do
  let rows := records.toArray
  let out := walk rows (initial rows.size)
  unless out.known.size == rows.size do throw (layoutError records out.known)
  return out.rank

end Vive.Core.Check.Inline
