-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.PackedPredicate

abbrev Frame := Nat → UInt64
-- A mutable slot starts with unknown variation. It becomes available only
-- after the current lap has assigned it from inputs with known variations.
abbrev Changes := Nat → Option UInt64

def put (f : Nat → α) (dst : Nat) (value : α) (i : Nat) : α :=
  if i = dst then value else f i

def input (s : Frame) : Arg → UInt64
  | .lit k => k
  | .reg i => s i

def step (s : Changes) : Arg → Option UInt64
  | .lit _ => some 0
  | .reg i => s i

def Related (x : Changes) (n : UInt64) (s t : Frame) :=
  ∀ i d, x i = some d → t i = s i + d*n

theorem Related.input (h : Related x n s t) (known : step x a = some d) :
    PackedPredicate.input t a = PackedPredicate.input s a + d*n := by
  cases a with
  | reg i => exact h i d known
  | lit k => simp [step] at known; simp [PackedPredicate.input,← known]

structure Calculation where
  dst : Nat
  op : Bin
  left : Arg
  right : Arg

def Calculation.value (c : Calculation) (s : Frame) :=
  c.op.eval (input s c.left) (input s c.right)

private def combined : Bin → Arg → Arg → UInt64 → UInt64 → Option UInt64
  | .add,_,_,x,y => some (x+y)
  | .mul,.lit k,_,_,y => some (k*y)
  | .mul,_,.lit k,x,_ => some (x*k)
  | .mul,_,_,x,y => if x = 0 ∧ y = 0 then some 0 else none
  | _,_,_,_,_ => none

def Calculation.delta? (c : Calculation) (s : Changes) := do
  let l ← step s c.left
  let r ← step s c.right
  combined c.op c.left c.right l r

private theorem combined_exact (check : combined op a b x y = some d)
    (hl : input t a = input s a + x*n) (hr : input t b = input s b + y*n) :
    op.eval (input t a) (input t b) = op.eval (input s a) (input s b) + d*n := by
  cases op <;> simp only [combined] at check
  case add =>
    cases Option.some.inj check
    rw [hl,hr,IR.Bin.eval,IR.Bin.eval,UInt64.add_mul]
    ac_rfl
  case mul =>
    cases a with
    | lit k =>
      simp at check
      subst d
      rw [hr]; simp only [IR.Bin.eval,input,UInt64.mul_add,UInt64.mul_assoc]
    | reg i =>
      cases b with
      | lit k =>
        simp at check
        subst d
        rw [hl]; simp only [IR.Bin.eval,input,UInt64.add_mul]
        ac_rfl
      | reg j =>
        simp at check
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := check
        simp [hl,hr]
  all_goals contradiction

private theorem delta_exact (ok : c.delta? x = some d) (h : Related x n s t) :
    Calculation.value c t = Calculation.value c s + d*n := by
  cases left : step x c.left <;> cases right : step x c.right <;>
    simp [Calculation.delta?,left,right] at ok
  exact combined_exact ok (h.input left) (h.input right)

def execute (s : Frame) : List Calculation → Frame
  | [] => s
  | c :: rest => execute (put s c.dst (c.value s)) rest

def derive (x : Changes) : List Calculation → Option Changes
  | [] => some x
  | c :: rest => do
    let d ← c.delta? x
    derive (put x c.dst (some d)) rest

theorem derive_exact (ok : derive x cs = some y) (h : Related x n s t) :
    Related y n (execute s cs) (execute t cs) := by
  induction cs generalizing x s t with
  | nil => cases Option.some.inj ok; exact h
  | cons c rest ih =>
    cases q : c.delta? x <;> simp [derive,q] at ok
    apply ih ok
    intro i d known
    by_cases same : i = c.dst
    · simp [put,same] at known ⊢
      subst d
      exact delta_exact q h
    · simp only [put,if_neg same] at known ⊢
      exact h i d known

theorem known_after (ok : derive x cs = some y)
    (before : (x i).isSome ∨ i ∈ cs.map Calculation.dst) : (y i).isSome := by
  induction cs generalizing x with
  | nil => cases Option.some.inj ok; simpa using before
  | cons c rest ih =>
    cases q : c.delta? x <;> simp [derive,q] at ok
    apply ih ok
    by_cases h : i = c.dst
    · simp [put,h]
    · simpa [put,h] using before

structure Address where
  cursor : Nat
  setup : List Calculation
  offset : Arg
  bytes : Nat
  field : Nat
  masked : Nat

def Address.updated (a : Address) := a.field :: a.masked :: a.setup.map Calculation.dst

def Address.changes (a : Address) (i : Nat) : Option UInt64 :=
  if i = a.cursor then some 1 else if i ∈ a.updated then none else some 0

structure Address.Valid (a : Address) : Prop where
  cursor : a.cursor ∉ a.updated
  exact : ∃ x, derive a.changes a.setup = some x ∧ step x a.offset = some a.bytes.toUInt64

def Address.check? (a : Address) : Option (PLift a.Valid) := do
  if cur : a.cursor ∉ a.updated then
    match calc_ : derive a.changes a.setup with
    | some x =>
      if stride : step x a.offset = some a.bytes.toUInt64 then
        return ⟨⟨cur,⟨x,calc_,stride⟩⟩⟩
      none
    | none => none
  else none

def Address.origin (a : Address) (s : Frame) := input (execute s a.setup) a.offset

/-- The projected read moves one field per cursor increment in the word ring,
    including when multiplication or addition wraps before the read. -/
theorem Address.contiguous (a : Address) (ok : a.Valid) (h : Related a.changes n s t) :
    a.origin t = a.origin s + a.bytes.toUInt64*n := by
  obtain ⟨_,x,calc_,stride⟩ := ok
  exact (derive_exact calc_ h).input stride

def Address.loaded (a : Address) (s : Frame) (field mask : UInt64) :=
  put (put (execute s a.setup) a.field field) a.masked (field &&& mask)

/-- Starting at the same cursor with the same invariant inputs, one successful
    lap reconstructs *all* word slots, including old contents observed on refusal. -/
theorem Address.reconstruct (a : Address) (ok : a.Valid) (h : Related a.changes 0 s t) :
    a.loaded s v mask = a.loaded t v mask := by
  obtain ⟨_,x,calc_,_⟩ := ok
  funext i
  by_cases m : i = a.masked
  · simp [loaded,put,m]
  by_cases f : i = a.field
  · simp [loaded,put,f]
  simp only [loaded,put,if_neg m,if_neg f]
  have has : (x i).isSome := by
    apply known_after calc_
    by_cases k : i ∈ a.setup.map Calculation.dst
    · exact .inr k
    · left
      simp [changes,updated,f,m,k]
      split <;> simp
  cases d : x i with
  | none => simp [d] at has
  | some v => simpa using ((derive_exact calc_ h) i v d).symm


private theorem execute_keeps (stable : i ∉ cs.map Calculation.dst) : execute s cs i = s i := by
  induction cs generalizing s with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at stable
    rw [execute,ih stable.2,put,if_neg stable.1]

theorem Address.loaded_keeps (a : Address) (stable : i ∉ a.updated) :
    a.loaded s v mask i = s i := by
  simp only [updated,List.mem_cons,not_or] at stable
  rw [loaded,put,if_neg stable.2.1,put,if_neg stable.1,execute_keeps stable.2.2]

/-- Effects of the accepted laps preceding the first hit or failed read. -/
def Address.passed (a : Address) (s : Frame) (mask : UInt64) : List UInt64 → Frame
  | [] => s
  | v :: rest =>
    let t := a.loaded s v mask
    a.passed (put t a.cursor (t a.cursor + 1)) mask rest

theorem Address.passed_keeps (a : Address) (stable : i ∉ a.updated) (other : i ≠ a.cursor) :
    a.passed s mask vs i = s i := by
  induction vs generalizing s with
  | nil => rfl
  | cons v rest ih => rw [passed,ih,put,if_neg other,loaded_keeps a stable]

theorem Address.passed_cursor (a : Address) (ok : a.Valid) :
    a.passed s mask vs a.cursor = s a.cursor + vs.length.toUInt64 := by
  induction vs generalizing s with
  | nil => simp [passed]
  | cons v rest ih =>
    rw [passed,ih,put,if_pos rfl,loaded_keeps a ok.cursor]
    simp [UInt64.ofNat_add,UInt64.add_assoc,UInt64.add_comm]

theorem Address.passed_related (a : Address) (ok : a.Valid) :
    Related a.changes vs.length.toUInt64 s (a.passed s mask vs) := by
  intro i d known
  by_cases cur : i = a.cursor
  · subst i
    simp [changes] at known
    simp [← known,passed_cursor a ok]
  · by_cases dest : i ∈ a.updated
    · simp [changes,cur,dest] at known
    · simp [changes,cur,dest] at known
      simp [← known,passed_keeps a dest cur]

/-- The next scalar address is exactly the selected lane of the packed run. -/
theorem Address.passed_origin (a : Address) (ok : a.Valid) :
    a.origin (a.passed s mask vs) = a.origin s + a.bytes.toUInt64 * vs.length.toUInt64 :=
  a.contiguous ok (a.passed_related ok)

def Address.jump (a : Address) (s : Frame) (n : UInt64) := put s a.cursor (s a.cursor+n)

/-- Advancing only the cursor and replaying one read reconstructs the frame
    after the complete scalar prefix. This applies at the matching lane or
    at the last valid lane before exhaustion or a short read. -/
theorem Address.passed_loaded (a : Address) (ok : a.Valid) :
    a.loaded (a.jump s vs.length.toUInt64) v mask = a.loaded (a.passed s mask vs) v mask := by
  apply a.reconstruct ok
  intro i d known
  by_cases cur : i = a.cursor
  · subst i
    simp [jump,put,passed_cursor a ok]
  · by_cases dest : i ∈ a.updated
    · simp [changes,cur,dest] at known
    · simp [jump,put,cur,passed_keeps a dest cur]

end Vive.Core.PackedPredicate
