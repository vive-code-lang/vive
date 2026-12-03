-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals

/-! Each literal descriptor in a checked worker identifies the exact
    byte array stored at its index, including when interning reused an
    earlier identical literal from another worker. -/
namespace Vive.Core.ByteLiterals

private abbrev Data := Array (Array UInt8)
private abbrev Buffer (α : Type) := MProd Data (Array α)

def Located (data : Array (Array UInt8)) (s : Slot) :=
  ∀ lit, s.byteLiteral = some lit → data[lit.region]? = some lit.data

def Declared (data : Array (Array UInt8)) (q : CheckedProc) := ∀ s ∈ q.decl.locals, Located data s

def Interned (p : Checked) := ∀ q ∈ p.procs, Declared p.byteData q

private def Preserved (a b : Data) := ∀ (i : Nat) val, a[i]? = some val → b[i]? = some val

private theorem Preserved.same : Preserved data data := fun _ _ h => h

private theorem Preserved.push : Preserved data (data.push v) := by
  intro i val found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  simp [Array.getElem?_push, Nat.ne_of_lt inside, found]

private theorem Preserved.located (h : Preserved data next) (old : Located data s) : Located next s :=
  fun _ lit => h _ _ (old _ lit)

private theorem Preserved.declared (h : Preserved data next) (old : Declared data q) : Declared next q :=
  fun s hit => h.located (old s hit)

private theorem missing (h : s.byteLiteral.isSome = false) : Located data s := by
  intro _ hit
  rw [hit] at h
  contradiction

private theorem absent (h : (q.decl.locals.any (·.byteLiteral.isSome)) = false) : Declared data q :=
  fun _ slot => missing (Bool.eq_false_iff.mpr (List.any_eq_false.mp h _ slot))

private theorem lookup (data : Data) (lit : ByteLiteral)
    (used : (data.findIdx? (· == lit.data)).getD data.size ≠ data.size) :
    data[(data.findIdx? (· == lit.data)).getD data.size]? = some lit.data := by
  cases hit : data.findIdx? (· == lit.data) with
  | none => simp [hit] at used
  | some i =>
    obtain ⟨bound, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hit
    simp only [Option.getD_some, getElem?_pos data i bound, beq_iff_eq.mp same]

private theorem collect {α} (xs : List α) (valid : Data → α → Prop) (initial : Data)
    (retained : ∀ {a b item}, Preserved a b → valid a item → valid b item)
    (step : α → Buffer α → Id (ForInStep (Buffer α)))
    (one : ∀ x s, ∃ data item, step x s = .yield ⟨data, s.2.push item⟩ ∧ Preserved s.1 data ∧ valid data item) :
    let out := (forIn xs ⟨initial, #[]⟩ step).run
    Preserved initial out.1 ∧ ∀ item ∈ out.2.toList, valid out.1 item := by
  let good := fun (s : Buffer α) => Preserved initial s.1 ∧ ∀ item ∈ s.2.toList, valid s.1 item
  have loop (xs : List α) (s : Buffer α) (h : good s) : good (forIn xs s step).run := by
    induction xs generalizing s with
    | nil => exact h
    | cons x xs ih =>
      obtain ⟨data, item, next, prefix_, added⟩ := one x s
      rw [List.forIn_cons, next]
      apply ih
      refine ⟨fun i v read => prefix_ _ _ (h.1 i v read), ?_⟩
      intro v member
      have either : v ∈ s.2.toList ∨ v = item := by simpa using member
      rcases either with earlier | rfl
      · exact retained prefix_ (h.2 v earlier)
      · exact added
  exact loop xs _ ⟨.same, by simp⟩

theorem intern_issued (p : Checked) : Interned (intern p) := by
  unfold intern
  split
  · simp only [pure_bind]
    generalize h : (forIn p.procs _ _ : Id (Buffer CheckedProc)) = result
    change ∀ q ∈ result.run.2.toList, Declared result.run.1 q
    suffices Preserved #[] result.run.1 ∧ ∀ q ∈ result.run.2.toList, Declared result.run.1 q from this.2
    rw [← h]
    apply collect _ Declared _ Preserved.declared
    intro proc buf
    split
    · rename_i none_
      exact ⟨_, proc, rfl, .same, absent (by simpa using none_)⟩
    generalize loc : (forIn proc.decl.locals _ _ : Id (Buffer Slot)) = locals
    have table : Preserved buf.1 locals.run.1 ∧ ∀ s ∈ locals.run.2.toList, Located locals.run.1 s := by
      rw [← loc]
      apply collect _ Located _ Preserved.located
      intro slot state
      split
      · rename_i lit found
        split
        · rename_i fresh
          refine ⟨_, _, rfl, .push, ?_⟩
          intro _ hit
          cases Option.some.inj hit
          simp [beq_iff_eq.mp fresh]
        · rename_i reused
          refine ⟨_, _, rfl, .same, ?_⟩
          intro _ hit
          cases Option.some.inj hit
          exact lookup _ _ (fun eq => reused (beq_iff_eq.mpr eq))
      · rename_i none_
        exact ⟨_, slot, rfl, .same, fun lit found => (none_ lit found).elim⟩
    exact ⟨_, _, rfl, table.1, table.2⟩
  · rename_i empty
    exact fun q member => absent (Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr empty) q member))

end Vive.Core.ByteLiterals
