-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Recover source positions by replaying a line's edits in reverse order.
    A shared search tree skips unaffected spans on long lines. -/
namespace Vive.Surface.Frame

/-- A replacement in the coordinates of the line immediately before
    the edit. Offsets and lengths count Unicode characters. -/
structure Replacement where
  start : Nat
  removed : Nat
  inserted : Nat

def Replacement.original (edit : Replacement) (offset : Nat) : Nat :=
  if offset < edit.start then offset
  else if offset < edit.start + edit.inserted then edit.start
  else offset - edit.inserted + edit.removed

/-- Replay edits until the token starts inside a replacement. Return
    the authored range and the offset within the inserted text. -/
@[specialize] def Replacement.lookup (changes : List Replacement) (off : Nat)
    (literal : α) (inserted : Nat → Nat → Nat → α) : α :=
  match changes with
  | [] => literal
  | e :: rest =>
    if off < e.start then Replacement.lookup rest off literal inserted
    else if off < e.start + e.inserted then
      let first := rest.foldl (fun pos edit => edit.original pos) e.start
      inserted first e.removed (off-e.start)
    else Replacement.lookup rest (e.original off) literal inserted

def Replacement.supplied (changes : List Replacement) (off : Nat) :=
  Replacement.lookup changes off false fun _ _ offset => offset == 0

namespace Replacement

/-- Authored offset and, for inserted text, the width replaced and
    the offset within the insertion. -/
abbrev Address := Nat × Option (Nat × Nat)
abbrev Query := Nat → Address

/-- Both histories translate the position. The first insertion supplies
    the width and relative offset even when an older edit overlaps it. -/
@[inline] private def andThen (a b : Query) (off : Nat) : Address :=
  let (i,first) := a off
  let (j,next) := b i
  (j,first <|> next)

private def hit (e : Replacement) (off : Nat) : Address :=
  (e.original off, if e.start ≤ off ∧ off < e.start + e.inserted then some (e.removed,off-e.start) else none)

def replay : List Replacement → Query
  | [] => fun offset => (offset,none)
  | e :: more => andThen e.hit (replay more)

private theorem replay_original (xs : List Replacement) (offset : Nat) :
    (replay xs offset).1 = xs.foldl (fun i e => e.original i) offset := by
  induction xs generalizing offset with
  | nil => rfl
  | cons e es ih => exact ih _

@[inline] private def apply (a : Address) (literal : α) (inserted : Nat → Nat → Nat → α) : α :=
  match a with
  | (_,none) => literal
  | (i,some (width,offset)) => inserted i width offset

private theorem replay_lookup (xs : List Replacement) (offset : Nat) (literal : α) (inserted : Nat → Nat → Nat → α) :
    apply (replay xs offset) literal inserted = lookup xs offset literal inserted := by
  induction xs generalizing offset with
  | nil => rfl
  | cons e es ih =>
    by_cases before : offset < e.start
    · simpa [lookup,before,replay,andThen,hit,original,Nat.not_le.mpr before] using ih offset
    by_cases inside : offset < e.start + e.inserted
    · simp [lookup,before,inside,replay,andThen,hit,original,Nat.le_of_not_gt before,apply,replay_original]
    · simpa [lookup,before,inside,replay,andThen,hit] using ih (e.original offset)

/-- Only positions in [start,stop) need to visit individual edits.
    The position at stop maps to prior on the original line. -/
private structure Index where
  start : Nat
  stop : Nat
  prior : Nat
  middle : Query
  ordered : start ≤ stop

@[inline] private def Index.find (index : Index) (offset : Nat) : Address :=
  if offset < index.start then (offset,none)
  else if index.stop ≤ offset then (offset-index.stop+index.prior,none)
  else index.middle offset

private def one (e : Replacement) : Index :=
  ⟨e.start,e.start+e.inserted,e.start+e.removed,fun i => (e.start,some (e.removed,i-e.start)),Nat.le_add_right ..⟩

private theorem one_find (e : Replacement) : (one e).find = e.hit := by
  funext offset
  simp only [one,Index.find,hit,original]
  by_cases before : offset < e.start
  · simp [before,Nat.not_le.mpr before]
  by_cases inside : offset < e.start + e.inserted
  · simp [before,inside,Nat.not_le.mpr inside,Nat.le_of_not_gt before]
  · simp [before,inside,Nat.le_of_not_gt inside]
    omega

/-- Express the second span in the coordinates of the first one. -/
private def Index.join (a b : Index) : Index :=
  ⟨min a.start b.start, a.stop + (b.stop - a.prior),
    b.prior + (a.prior - b.stop), fun i => andThen a.find b.find i, by have := a.ordered; omega⟩

private theorem join_find (a b : Index) :
    (a.join b).find = andThen a.find b.find := by
  funext offset
  have ha := a.ordered
  have hb := b.ordered
  by_cases before : offset < min a.start b.start
  · simp [Index.find,Index.join,andThen,before,show offset < a.start by omega,show offset < b.start by omega]
  by_cases after : a.stop + (b.stop-a.prior) ≤ offset
  · simp [Index.find,Index.join,andThen,before,after,show ¬ offset < a.start by omega,
      show a.stop ≤ offset by omega,show ¬ offset - a.stop + a.prior < b.start by omega,
      show b.stop ≤ offset - a.stop + a.prior by omega]
    omega
  · simp [Index.find,Index.join,before,after]

private theorem query_assoc (a b c : Query) : andThen (andThen a b) c = andThen a (andThen b c) := by
  funext x
  simp only [andThen]
  cases a x with
  | mk y u => cases b y with
    | mk z v => cases c z; cases u <;> cases v <;> rfl

private theorem join_assoc (a b c : Index) : (a.join b).join c = a.join (b.join c) := by
  have mid : andThen (a.join b).find c.find = andThen a.find (b.join c).find := by
    rw [join_find,join_find,query_assoc]
  simp only [Index.join,Index.mk.injEq]
  exact ⟨by omega,by omega,by omega,mid⟩

private def empty : Index := ⟨0,0,0,replay [],by decide⟩

private theorem empty_find : empty.find = replay [] := by
  funext x
  simp [Index.find,empty,replay]

private abbrev Stack := List (Nat × Index)

/-- One pending tree per power of two. Combine adjacent trees of
    equal height to keep queries shallow as the history grows. -/
private def push (n : Nat) (a : Index) : Stack → Stack
  | [] => [(n,a)]
  | (m,b)::tail =>
    if n == m then push (n+1) (a.join b) tail else (n,a)::(m,b)::tail

private def finish : Stack → Index
  | [] => empty
  | [(_,a)] => a
  | (_,a)::tail => a.join (finish tail)

private theorem finish_cons (k) (a : Index) (xs : Stack) :
    (finish ((k,a)::xs)).find = andThen a.find (finish xs).find ∧
    (finish ((k,a)::xs)).stop = a.stop + ((finish xs).stop - a.prior) := by
  cases xs with
  | nil =>
    refine ⟨?_,by simp [finish,empty]⟩
    funext off
    simp [finish,empty_find,andThen,replay]
  | cons b rest => exact ⟨join_find ..,rfl⟩

private theorem push_finish (n) (a : Index) (tail : Stack) :
    finish (push n a tail) = finish ((n,a)::tail) := by
  induction tail generalizing a n with
  | nil => rfl
  | cons b xs ih =>
    cases b
    simp only [push]
    split
    · rw [ih]
      cases xs with
      | nil => rfl
      | cons x rest => exact join_assoc ..
    · rfl

/-- Beyond this position no insertion can contribute a token boundary. -/
def stop : List Replacement → Nat
  | [] => 0
  | e :: rest => e.start+e.inserted + (stop rest - (e.start+e.removed))

private def index (xs : List Replacement) : Index :=
  finish (xs.foldr (fun e rest => push 0 (one e) rest) [])

private theorem index_ok (xs : List Replacement) :
    (index xs).find = replay xs ∧ (index xs).stop = stop xs := by
  induction xs with
  | nil => exact ⟨empty_find,rfl⟩
  | cons e xs ih =>
    simp only [index,List.foldr_cons,push_finish,finish_cons,one_find,replay,stop]
    exact ⟨congrArg (andThen (hit e)) ih.1,congrArg (fun n => e.start+e.inserted+(n-(e.start+e.removed))) ih.2⟩

/-- A row may share the indexed lookup of its exact sequence of edits. -/
abbrev Cache (xs : List Replacement) := Option (Thunk {i : Index // i.find = replay xs ∧ i.stop = stop xs})

@[inline] def Cache.beyond (cache : Cache xs) (off : Nat) :=
  cache.any fun i => i.get.val.stop ≤ off

theorem Cache.beyond_stop {cache : Cache xs} (yes : cache.beyond off) : stop xs ≤ off := by
  cases cache with
  | none => simp [beyond] at yes
  | some i => simpa [beyond,i.get.property.2] using yes

/-- Replay short histories directly. For 64 or more edits, build the
    index on the first query and share it across the row. -/
def cached (xs : List Replacement) : Cache xs :=
  if (xs.drop 63).isEmpty then none else some (Thunk.mk fun _ => ⟨index xs,index_ok xs⟩)

abbrev position (xs : List Replacement) (_ : Cache xs) (off : Nat) : Nat :=
  xs.foldl (fun pos e => e.original pos) off

@[inline] private def indexedPosition (xs : List Replacement) (cache : Cache xs) (off : Nat) : Nat :=
  match cache with
  | none => xs.foldl (fun pos e => e.original pos) off
  | some i => (i.get.val.find off).1

@[csimp] private theorem position_eq : position = indexedPosition := by
  funext xs cache off
  cases cache with
  | none => rfl
  | some i => simp only [position,indexedPosition,i.get.property.1,replay_original]

abbrev read (xs : List Replacement) (_ : Cache xs) (off : Nat)
    (literal : α) (inserted : Nat → Nat → Nat → α) : α :=
  lookup xs off literal inserted

@[inline] private def indexedRead (xs : List Replacement) (cache : Cache xs) (off : Nat)
    (literal : α) (inserted : Nat → Nat → Nat → α) : α :=
  match cache with
  | none => lookup xs off literal inserted
  | some i => apply (i.get.val.find off) literal inserted

@[csimp] private theorem read_eq : @read = @indexedRead := by
  funext α xs cache off no yes
  cases cache with
  | none => rfl
  | some i => simp only [read,indexedRead,i.get.property.1,replay_lookup]

end Replacement
end Vive.Surface.Frame
