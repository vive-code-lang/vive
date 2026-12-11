-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Host

/-!
# Binding host arguments (VC-001, VC-013)

A byte argument contributes a descriptor into the caller's region table.
Strings contribute their UTF-8 bytes. A record or slice contributes its
children's regions in order, with a separate region for each occurrence.
The judgment records the first available region index and the actual bytes
appended, independently of the table preceding the call.
-/

namespace ViveProofs.HostEntry

open Vive.Core Reference

/-- Host integers must have a canonical word encoding inside the declared domain. -/
def Encodable (d : IntDomain) (n : UInt64) : Prop :=
  let value := d.rep.decode n
  intWord value = n ∧ d.lo ≤ value ∧ value ≤ d.hi

mutual

/-- The value and additional byte regions supplied by one host argument. -/
inductive Binding (rs : List Record) : Ty → HostInput → Nat → Value → Array ByteArray → Prop where
  | fp : Binding rs (.fp p) (.fp p bits) start (.fp p bits) #[]
  | word : Binding rs .word (.word n) start (.word n) #[]
  | integer (valid : Encodable d n) : Binding rs (.integer d) (.word n) start (integerValue d n) #[]
  | octet (valid : Encodable .octet n) : Binding rs .octet (.word n) start (.octet n.toUInt8) #[]
  | boolean : Binding rs .boolean (.boolean b) start (.word (if b then 1 else 0)) #[]
  | span : Binding rs .span (.span words) start (.span words) #[]
  | bytes : Binding rs .bytes (.bytes bytes) start (.byteView ⟨start, 0, bytes.size⟩) #[bytes]
  | packed : Binding rs (.packedBytes false fmt) (.bytes bytes) start (.byteView ⟨start, 0, bytes.size⟩) #[bytes]
  | packedEdit : Binding rs (.packedBytes true fmt) (.mutbytes bytes) start (.byteView ⟨start, 0, bytes.size⟩) #[bytes]
  | mutable : Binding rs .mutbytes (.mutbytes bytes) start (.byteView ⟨start, 0, bytes.size⟩) #[bytes]
  | text : Binding rs (.host .text) (.text s) start (.byteView ⟨start, 0, s.toUTF8.size⟩) #[s.toUTF8]
  | record (declared : rs.find? (·.name == n) = some r) (arity : inputs.length = r.fields.length)
      (fields : Items rs ((r.fields.map Field.ty).zip inputs) start values added) :
      Binding rs (.host (.record n)) (.record n inputs) start (.reference (.record values)) added
  | slice (element : ty.hostElement? = some elem)
      (items : Items rs (xs.map fun x => (elem, x)) start values added) :
      Binding rs ty (.slice xs) start (.slice values.toArray 0 values.length) added

/-- Fields and elements advance the next region index by their own contributions. -/
inductive Items (rs : List Record) : List (Ty × HostInput) → Nat → List Value → Array ByteArray → Prop where
  | nil : Items rs [] start [] #[]
  | cons (head : Binding rs pair.1 pair.2 start v first)
      (tail : Items rs pairs (start + first.size) values rest) :
      Items rs (pair :: pairs) start (v :: values) (first ++ rest)

end

private def Exactly (p : Checked) (ty : Ty) (x : HostInput) (rs : Array ByteArray) : Prop :=
  ∀ v result, bindHostInput p ty x rs = .ok (v, result) ↔
    ∃ added, Binding p.records ty x rs.size v added ∧ result = rs ++ added

private def collect (p : Checked) (field : α → Ty × HostInput) (push : β → Value → β)
    (x : α) (s : MProd (Array ByteArray) β) : Result (ForInStep (MProd (Array ByteArray) β)) := do
  let (v, next) ← bindHostInput p (field x).1 (field x).2 s.fst
  return .yield ⟨next, push s.snd v⟩

/-- The accumulator may reverse the field list or grow an array of elements. -/
private theorem collect_iff (p : Checked) (field : α → Ty × HostInput) (push : β → Value → β)
    (xs : List α) (s result : MProd (Array ByteArray) β)
    (child : ∀ x ∈ xs, ∀ rs, Exactly p (field x).1 (field x).2 rs) :
    forIn xs s (collect p field push) = .ok result ↔
      ∃ values added, Items p.records (xs.map field) s.fst.size values added ∧
        result = ⟨s.fst ++ added, values.foldl push s.snd⟩ := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro eq
      cases eq
      exact ⟨[], #[], .nil, by simp⟩
    · rintro ⟨_, _, h, rfl⟩
      cases h
      simp [pure, Except.pure]
  | cons x xs ih =>
    have head := child x (by simp) s.fst
    have tail := fun state => ih state (fun y hit => child y (.tail _ hit))
    rw [List.forIn_cons]
    constructor
    · intro run
      obtain ⟨_, step, run⟩ := Result.bind_ok run
      obtain ⟨⟨v, next⟩, got, eq⟩ := Result.bind_ok step
      cases eq
      obtain ⟨first, bound, rfl⟩ := (head v next).mp got
      obtain ⟨values, rest, more, rfl⟩ := (tail _).mp run
      refine ⟨v :: values, first ++ rest, .cons bound ?_, by simp⟩
      simpa using more
    · rintro ⟨_, _, all, rfl⟩
      cases all with
      | cons bound more =>
        rename_i values rest
        have got := (head _ _).mpr ⟨_, bound, rfl⟩
        simp only [collect, got, bind, Except.bind, pure, Except.pure]
        apply (tail _).mpr
        exact ⟨values, rest, by simpa using more, by simp⟩

private theorem reversed (xs acc : List Value) :
    xs.foldl (fun vs v => v :: vs) acc = xs.reverse ++ acc := by
  induction xs generalizing acc <;> simp_all

private theorem pushed (xs : List Value) (arr : Array Value) :
    xs.foldl Array.push arr = arr ++ xs.toArray := by
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; apply Array.toList_inj.mp; simp

private theorem encoded {d : IntDomain} {n : UInt64} :
    (intWord (d.rep.decode n) == n && d.contains (d.rep.decode n)) = true ↔ Encodable d n := by
  simp [Encodable, IntDomain.contains]

private theorem exactly (p : Checked) (ty : Ty) (x : HostInput) (rs : Array ByteArray) :
    Exactly p ty x rs := by
  induction ty, x, rs using bindHostInput.induct p <;> intro v result
  case case1 | case6 | case11 =>
    simp only [bindHostInput, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨#[], by constructor, by simp⟩
    · rintro ⟨_, bound, rfl⟩
      cases bound
      simp
  case case7 | case8 | case9 | case10 | case12 =>
    simp only [bindHostInput, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, by constructor, by simp⟩
    · rintro ⟨_, bound, rfl⟩
      cases bound
      simp
  case case2 rs d n ty value ok | case4 rs n ty value ok =>
    dsimp [value, ty, Ty.intDomain?] at ok
    simp only [bindHostInput, Ty.intDomain?, Option.get!_some] at *
    rw [if_pos ok]
    constructor
    · intro eq
      cases eq
      refine ⟨#[], ?_, by simp⟩
      first
      | exact .integer (encoded.mp ok)
      | simpa [integerValue] using (Binding.octet (rs := p.records) (start := rs.size) (encoded.mp ok))
    · rintro ⟨_, bound, rfl⟩
      cases bound
      simp [integerValue, pure, Except.pure, bind, Except.bind]
  case case3 rs d n ty value bad | case5 rs n ty value bad =>
    dsimp [value, ty, Ty.intDomain?] at bad
    simp only [bindHostInput, Ty.intDomain?, Option.get!_some] at *
    rw [if_neg bad]
    constructor
    · intro eq; cases eq
    · rintro ⟨_, bound, _⟩
      cases bound
      rename_i check _
      exact (bad (encoded.mpr check)).elim
  case case13 rs n actual fields r hit valid ih =>
    obtain ⟨same, arity⟩ := Bool.and_eq_true_iff.mp valid
    cases eq_of_beq same
    let field := Prod.map Field.ty (@id HostInput)
    let push (vs : List Value) v := v :: vs
    have loop := fun s => collect_iff p field push (r.fields.zip fields) ⟨rs, []⟩ s
      (fun pair h mem => ih pair h ⟨mem, []⟩)
    simp only [bindHostInput, hit, valid, ↓reduceIte, pure_bind]
    change (forIn _ ⟨rs, []⟩ (collect p field push) >>= _) = _ ↔ _
    constructor
    · intro h
      obtain ⟨s, got, done⟩ := Result.bind_ok h
      obtain ⟨values, added, items, rfl⟩ := (loop _).mp got
      simp only [push, reversed, List.append_nil, List.reverse_reverse] at done
      cases done
      refine ⟨_, .record hit (eq_of_beq arity) ?_, rfl⟩
      rw [List.zip_map_left]
      exact items
    · rintro ⟨added, bound, rfl⟩
      cases bound with
      | @record _ _ _ _ values _ found _ items =>
        cases Option.some.inj (found.symm.trans hit)
        rw [List.zip_map_left] at items
        have got := (loop ⟨rs ++ added, values.reverse⟩).mpr ⟨values, added, items, by simp [push, reversed]⟩
        rw [got]
        simp [bind, Except.bind, pure, Except.pure]
  case case16 ty rs items e hit ih =>
    let field := fun x : HostInput => (e, x)
    have loop := fun s => collect_iff p field Array.push items ⟨rs, #[]⟩ s
      (fun x h mem => ih x h ⟨mem, #[]⟩)
    simp only [bindHostInput, hit, pure_bind]
    change (forIn _ ⟨rs, #[]⟩ (collect p field Array.push) >>= _) = _ ↔ _
    constructor
    · intro h
      obtain ⟨s, got, done⟩ := Result.bind_ok h
      obtain ⟨values, added, bound, rfl⟩ := (loop _).mp got
      simp only [pushed, Array.empty_append, List.size_toArray] at done
      cases done
      exact ⟨_, .slice hit bound, rfl⟩
    · rintro ⟨added, bound, rfl⟩
      cases bound with
      | slice found items =>
        rename_i values
        cases Option.some.inj (found.symm.trans hit)
        have got := (loop ⟨rs ++ added, values.toArray⟩).mpr ⟨values, added, items, by simp [pushed]⟩
        rw [got]
        simp [bind, Except.bind, pure, Except.pure]
  case case14 rs n actual values r hit bad ih =>
    simp only [bindHostInput, hit, bad, ↓reduceIte]
    constructor
    · intro eq; cases eq
    · rintro ⟨_, bound, _⟩
      cases bound with
      | record found size items =>
        cases Option.some.inj (found.symm.trans hit)
        simp [size] at bad
  case case15 rs n actual values absent =>
    have none_ : p.records.find? (·.name == n) = none := Option.eq_none_iff_forall_not_mem.mpr absent
    simp only [bindHostInput, none_]
    constructor
    · intro eq; cases eq
    · rintro ⟨_, bound, _⟩
      cases bound with
      | record found _ _ => exact (absent _ found).elim
  case case17 ty rs items absent =>
    have none_ : ty.hostElement? = none := Option.eq_none_iff_forall_not_mem.mpr absent
    simp only [bindHostInput, none_]
    constructor
    · intro eq; cases eq
    · rintro ⟨_, bound, _⟩
      cases bound with
      | slice found _ => exact (absent _ found).elim
  case case18 rs a b bits same =>
    cases eq_of_beq same
    simp only [bindHostInput, beq_self_eq_true, ↓reduceIte, pure_bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨#[], .fp, by simp⟩
    · rintro ⟨_, bound, rfl⟩
      cases bound
      simp [bind, Except.bind]
  case case19 rs a b bits diff =>
    rw [bindHostInput.eq_13, if_neg diff]
    constructor
    · intro eq; cases eq
    · rintro ⟨_, bound, _⟩
      cases bound
      exact (diff (beq_self_eq_true _)).elim
  case case20 =>
    rw [bindHostInput.eq_14] <;> try assumption
    constructor
    · intro eq; cases eq
    · rintro ⟨_, bound, _⟩
      cases bound <;> exfalso <;> solve_by_elim

/-- The reference binder succeeds exactly for the values and appended
regions described by the host contract. All pre-existing regions survive. -/
theorem bind_iff {p : Checked} : bindHostInput p ty x before = .ok (value, after) ↔
    ∃ added, Binding p.records ty x before.size value added ∧ after = before ++ added :=
  exactly p ty x before value after

end ViveProofs.HostEntry
