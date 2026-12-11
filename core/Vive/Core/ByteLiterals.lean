-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Core.IR.Program

namespace Vive.Core.ByteLiterals

abbrev Payload := Array UInt8
abbrev Pool := Array Payload

def descriptor (size : Nat) (data : Payload) (location : String) : Slot :=
  { name := s!"(byte literal {size})", ty := .bytes, live := true, location := some location,
    byteSource := some (.literal {data}) }

private abbrev localMatch (s : Slot) (data : Payload) : Bool :=
  s.byteLiteral.any fun b => b.linked.isNone && b.data == data

/-- A local descriptor is shared only with an unlinked literal. -/
def bind (slots : Array Slot) (data : Payload) (location : String) : String × Array Slot :=
  match slots.find? (fun s => localMatch s data) with
  | some slot => (slot.name, slots)
  | none =>
    let slot := descriptor slots.size data location
    (slot.name, slots.push slot)

/-- Hash the decoded bytes with FNV-1a. Table lookups compare whole payloads. -/
local instance : Hashable Payload where
  hash bytes := bytes.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

/-- A procedure with one distinct literal needs no hash table. -/
inductive Ordinals where
  | empty
  | single (bytes : Payload) (index : Nat)
  | table (positions : Std.HashMap Payload Nat)

private def Ordinals.get? (t : Ordinals) (bytes : Payload) : Option Nat :=
  match t with
  | .empty => none
  | .single x i => if x == bytes then some i else none
  | .table positions => positions[bytes]?

@[inline] private def Ordinals.offer (t : Ordinals) (bytes : Payload) (n : Nat) : Option Nat × Ordinals :=
  match t with
  | .empty => (none, .single bytes n)
  | .single x i =>
    if x == bytes then (some i, t) else
      (none, .table ((({} : Std.HashMap Payload Nat).insert x i).insert bytes n))
  | .table positions =>
    let (found, next) := positions.getThenInsertIfNew? bytes n
    (found, .table next)

private theorem Ordinals.offered (t : Ordinals) (bytes : Payload) (n : Nat) :
    let next := t.offer bytes n
    next.1 = t.get? bytes ∧ ∀ x,
      next.2.get? x = if bytes == x ∧ ¬(t.get? bytes).isSome then some n else t.get? x := by
  cases t with
  | empty => simp [offer, get?]
  | single x i =>
    by_cases same : x = bytes
    · simp [offer, get?, same]
    · simp [offer, get?, same, Std.HashMap.getElem?_insert]
  | table positions =>
    simp only [offer, get?, Std.HashMap.getThenInsertIfNew?_snd,
      Std.HashMap.getElem?_insertIfNew, Std.HashMap.getThenInsertIfNew?_fst,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?]
    simp

/-- Entries are numbered in order of first use. The same index locates
    local descriptors and linked regions by their decoded bytes. -/
structure Registry (carries : α → Payload → Bool) where
  data : Array α
  first : Ordinals
  located : ∀ b, first.get? b = data.findIdx? (fun x => carries x b)

variable {α : Type} {carries : α → Payload → Bool}

def Registry.empty : Registry carries := ⟨#[], .empty, by simp [Ordinals.get?]⟩

private theorem Registry.recorded (r : Registry carries) (bytes : Payload) (item : α)
    (same : ∀ x, carries item x = (bytes == x)) (x : Payload) :
    let next := r.first.offer bytes r.data.size
    next.2.get? x = (if next.1.isSome then r.data else r.data.push item).findIdx? (fun y => carries y x) := by
  dsimp only
  obtain ⟨prior, lookup⟩ := r.first.offered bytes r.data.size
  rw [lookup, prior]
  cases e : r.first.get? bytes with
  | some i => simp [r.located]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, not_false_eq_true, and_true, if_false,
      Array.push_eq_append_singleton, Array.findIdx?_append, ← r.located]
    by_cases h : bytes = x
    · subst x
      simp [e, same]
    · simp [h, same]

@[inline] def Registry.record (r : Registry carries) (bytes : Payload) (make : Nat → α)
    (same : ∀ i x, carries (make i) x = (bytes == x)) : Nat × Registry carries :=
  let next := r.first.offer bytes r.data.size
  let data := if next.1.isSome then r.data else r.data.push (make r.data.size)
  (next.1.getD r.data.size, ⟨data, next.2, r.recorded bytes _ (same _)⟩)

theorem Registry.record_eq (r : Registry carries) (bytes : Payload) (make : Nat → α) (same) :
    let out := r.record bytes make same
    let prior := r.data.findIdx? (fun s => carries s bytes)
    (out.1, out.2.data) =
      (prior.getD r.data.size, if prior.isSome then r.data else r.data.push (make r.data.size)) := by
  simp only [Registry.record, (r.first.offered bytes r.data.size).1, r.located]

abbrev Locals := Registry localMatch

def Locals.bind (pool : Locals) (bytes : Payload) (loc : String) : String × Locals :=
  let (i, next) := pool.record bytes (fun n => descriptor n bytes loc) (fun _ _ => rfl)
  (next.data[i]!.name, next)

theorem Locals.bind_eq (pool : Locals) (bytes : Payload) (loc : String) :
    let out := pool.bind bytes loc
    (out.1, out.2.data) = ByteLiterals.bind pool.data bytes loc := by
  unfold Locals.bind
  have match_ := pool.record_eq bytes (fun n => descriptor n bytes loc) (fun _ _ => rfl)
  generalize pool.record bytes (fun n => descriptor n bytes loc) _ = pair at match_ ⊢
  obtain ⟨index, next⟩ := pair
  dsimp only at match_ ⊢
  obtain ⟨ix, data⟩ := Prod.mk.inj match_
  rw [ix, data, ByteLiterals.bind]
  cases eq : pool.data.findIdx? (fun s => localMatch s bytes) with
  | none =>
    have no : pool.data.find? (fun s => localMatch s bytes) = none :=
      Array.find?_eq_none.mpr (by simpa using Array.findIdx?_eq_none_iff.mp eq)
    simp [no, getElem!_pos]
  | some i =>
    obtain ⟨inside, hit, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp eq
    have yes : pool.data.find? (fun s => localMatch s bytes) = some pool.data[i] :=
      Array.find?_eq_some_iff_getElem.mpr ⟨hit, i, inside, rfl, by simpa using before⟩
    simp [yes, getElem!_pos pool.data i inside]

theorem Locals.fresh {pool next : Locals} (hit : pool.bind bytes loc = (name, next))
    (added : next.data.size ≠ pool.data.size) : next.data.back! = descriptor pool.data.size bytes loc := by
  have same := pool.bind_eq bytes loc
  rw [hit, ByteLiterals.bind] at same
  split at same
  · exact (added (congrArg Array.size (Prod.mk.inj same).2)).elim
  rw [(Prod.mk.inj same).2, Array.back!_push]

abbrev Regions := Registry (fun (a b : Payload) => a == b)

@[inline] def Regions.register (pool : Regions) (bytes : Payload) : Nat × Regions :=
  pool.record bytes (fun _ => bytes) (fun _ _ => rfl)

@[inline] def internSlot (slot : Slot) : StateM Regions Slot := fun pool =>
  if let some literal := slot.byteLiteral then
    let (region, pool) := pool.register literal.data
    ({slot with byteSource := some (.literal {literal with region})}, pool)
  else (slot, pool)

@[inline] def internProc (proc : CheckedProc) : StateM Regions CheckedProc := do
  unless proc.decl.locals.any (·.byteLiteral.isSome) do return proc
  let locals ← proc.decl.locals.mapM internSlot
  return {proc with decl := {proc.decl with locals}}

/-- Reassign region indices after specialization as well as on the first check.
    Only the reference host needs the pool. Native workers embed the same data. -/
def intern (p : Checked) : Checked :=
  if p.procs.any (fun proc => proc.decl.locals.any (·.byteLiteral.isSome)) then
    let (procs, pool) := (p.procs.mapM internProc).run .empty
    {p with procs, byteData := pool.data}
  else p

end Vive.Core.ByteLiterals
