-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Reference.FrameOccupancy.Composition

namespace Vive.Core.Reference.Interleaving

inductive Scalar where
  | word | octet
  deriving DecidableEq, Repr, Hashable, Inhabited

def Scalar.accepts : Scalar → Value → Prop
  | .word, .word _ | .octet, .octet _ => True
  | _, _ => False

/-- Shape of an immutable target along a selected path, outermost field first. -/
def Scalar.shaped (k : Scalar) : List Nat → Value → Prop
  | [], v => k.accepts v
  | j :: rest, .record xs => ∃ x, xs[j]? = some x ∧ k.shaped rest x
  | _ :: _, _ => False

abbrev Fields := List (List Nat × Scalar)

def Fields.accepts (fields : Fields) (x : Value) : Prop :=
  ∀ path k, fields.lookup path = some k → k.shaped path.reverse x

/-- A live nonscalar input carries its formal index across moves and
    product opening. A derived loan records the input it borrows. -/
inductive Cell where
  | empty
  | scalar (kind : Scalar)
  | reference (i : Nat) (fields : Fields)
  | slice (i : Nat) (fields : Fields)
  | derived (i : Nat) (fields : Fields)
  | words (i : Nat)
  | bytes (i : Nat) (write : Bool)
  | owned (i : Nat)
  | boxed (i : Nat)
  | payload (i : Nat)
  deriving DecidableEq, Hashable, Inhabited, Repr

def Cell.token : Cell → Option Nat
  | .reference i _ | .slice i _ | .words i | .bytes i _ | .owned i | .boxed i | .payload i => some i
  | _ => none

def Cell.present (c : Cell) := c != .empty

def Cell.fields? : Cell → Option Fields
  | .reference _ fields | .derived _ fields => some fields
  | _ => none

abbrev Row := Array Cell

def tokens (a : Row) := a.toList.filterMap Cell.token

def Scalar.ofType : Ty → Option Scalar
  | .word | .boolean => some .word
  | .octet => some .octet
  | _ => none

private def fieldKind (records : List Record) : Ty → List Nat → Option Scalar
  | t, [] => Scalar.ofType t
  | .named n args, i :: rest => do
    let r ← records.find? (·.name == n)
    let field ← (r.fieldsAt args)[i]?
    fieldKind records field.ty rest
  | _, _ => none

private def projected (q : CheckedProc) : List (List Nat) :=
  (q.code.toList.filterMap fun
    | .step (.scalar _ (.project _ ⟨true,fields⟩)) .. => some fields
    | _ => none).eraseDups

def kind (records : List Record) (paths : List (List Nat)) (ty : Ty) (i : Nat) : Cell :=
  if let some t := Scalar.ofType ty then .scalar t else
  let fields t := paths.filterMap fun path => (fieldKind records t path.reverse).map (path,·)
  match ty with
  | .bytes => .bytes i false
  | .mutbytes => .bytes i true
  | .span | .owner => .words i
  | .ref t => .reference i (fields t)
  | .slice t => .slice i (fields t)
  | _ => if FrameOccupancy.Composition.productSize records ty == some 1 then .boxed i else .owned i

def inputs (p : Checked) (q : CheckedProc) : Row :=
  let paths := if q.code.any (· matches .step (.call ..) ..) then
    ((q :: p.procs).flatMap projected).eraseDups else projected q
  q.decl.args.zipIdx.toArray.map fun (s,i) => if s.live then kind p.records paths s.ty i else .empty

theorem inputs_borrowed (i : Fin q.decl.args.length) (borrowed : q.decl.args[i].ty.isBorrowed = true) :
    (inputs p q)[i.val]! = .empty ∨ (inputs p q)[i.val]!.token = some i.val := by
  rw [getElem!_pos _ _ (by simp [inputs,i.isLt])]
  simp only [inputs, Array.getElem_map, List.getElem_toArray, List.getElem_zipIdx, Nat.zero_add]
  split
  · right
    generalize q.decl.args[i].ty = ty at borrowed ⊢
    cases ty <;> first | contradiction | rfl
  · exact .inl rfl

def initial (p : Checked) (q : CheckedProc) :=
  inputs p q ++ Array.replicate q.decl.locals.length Cell.empty

def Cell.holds (args : Slots) (value : Option Value) : Cell → Prop
  | .empty => value = none
  | .scalar k => ∃ x, value = some x ∧ k.accepts x
  | .reference i fields => ∃ x, args[i]! = some (.reference x) ∧ value = args[i]! ∧ fields.accepts x
  | .slice i fields => ∃ xs lo hi, args[i]! = some (.slice xs lo hi) ∧ value = args[i]! ∧
      ∀ (index : Nat) v, (xs.toSubarray lo hi)[index]? = some v → fields.accepts v
  | .derived i fields => ∃ xs lo hi, ∃ (index : Nat) (x : Value), args[i]! = some (.slice xs lo hi) ∧ value = some (.reference x) ∧
      (xs.toSubarray lo hi)[index]? = some x ∧ fields.accepts x
  | .bytes i _ => ∃ v, args[i]! = some (.byteView v) ∧ value = args[i]!
  | .words i => value = args[i]! ∧ ((∃ xs, value = some (.span xs)) ∨ (∃ id xs, value = some (.owner id xs)))
  | .owned i => value = args[i]! ∧ value.isSome = true
  | .boxed i => ∃ x, args[i]! = some (.record [x]) ∧ value = args[i]!
  | .payload i => ∃ x, args[i]! = some (.record [x]) ∧ value = some x

theorem Cell.occupation {cell : Cell} (h : cell.holds args v) : v.isSome = cell.present := by
  cases cell <;> simp only [holds] at h <;> simp [present]
  case empty => simp [h]
  case scalar => obtain ⟨_,rfl,_⟩ := h; rfl
  case reference => obtain ⟨_,hv,rfl,_⟩ := h; simp [hv]
  case slice => obtain ⟨_,_,_,hv,rfl,_⟩ := h; simp [hv]
  case derived => obtain ⟨_,_,_,_,_,_,rfl,_⟩ := h; rfl
  case bytes => obtain ⟨_,hv,rfl⟩ := h; simp [hv]
  case words => rcases h.2 with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rfl
  case owned => exact h.2
  case boxed => obtain ⟨_,hv,rfl⟩ := h; simp [hv]
  case payload => obtain ⟨_,_,rfl⟩ := h; rfl

structure Realizes (args : Slots) (row : Row) (s : Slots) : Prop where
  size : row.size = s.size
  slot : ∀ i : Nat, row[i]!.holds args s[i]!

private theorem kind_token (seen : (kind records paths ty i).holds args (some x))
    (linear : ∀ k : Scalar, ¬k.accepts x) : (kind records paths ty i).token = some i := by
  unfold kind at seen ⊢
  cases sk : Scalar.ofType ty with
  | some k =>
    rw [sk] at seen
    obtain ⟨_,same,shape⟩ := seen
    cases same
    exact (linear k shape).elim
  | none =>
    simp only [sk]
    split <;> first | rfl | split <;> rfl

/-- Every live nonscalar input carries its own formal index. -/
theorem Realizes.incoming (ready : Realizes args (inputs p q) args)
    (live : args[i]! = some x) (linear : ∀ k : Scalar, ¬k.accepts x) : i ∈ tokens (inputs p q) := by
  have valid : i < (inputs p q).size := by
    rw [ready.size]
    by_cases h : i < args.size
    · exact h
    · rw [getElem!_neg args i h] at live; contradiction
  have cell := ready.slot i
  rw [live,getElem!_pos (inputs p q) i valid] at cell
  refine List.mem_filterMap.mpr ⟨(inputs p q)[i],by simp,?_⟩
  simp only [inputs, Array.getElem_map, List.getElem_toArray, List.getElem_zipIdx, Nat.zero_add] at cell ⊢
  split at cell <;> rename_i occupied
  · rw [if_pos occupied]; exact kind_token cell linear
  · contradiction

theorem Realizes.put (h : Realizes args a s) (i : Nat) (value : cell.holds args v) :
    Realizes args (a.set! i cell) (s.set! i v) := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds,h.size], fun j => ?_⟩
  have old := h.slot j
  simp only [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds,h.size] at old ⊢
  split <;> try exact old
  split <;> first | exact value | rfl

def withLocals (q : CheckedProc) (row : Row) := row ++ Array.replicate q.decl.locals.length Cell.empty

theorem Realizes.enter (prepared : Realizes args row values)
    (vacant : q.decl.locals.all (·.byteSource.isNone) = true) :
    Realizes args (withLocals q row) (entrySlots q values) := by
  rw [entry_vacant_locals ⟨rfl, vacant⟩]
  unfold withLocals
  refine ⟨by simp [prepared.size], fun i => ?_⟩
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append,prepared.size]
  split
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using prepared.slot i
  · simp only [Array.getElem?_replicate]
    split <;> rfl

theorem Realizes.append (h : Realizes args a s) (k : Realizes args b t) :
    Realizes args (a ++ b) (s ++ t) := by
  refine ⟨by simp [h.size,k.size], fun i => ?_⟩
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append,h.size]
  split
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h.slot i
  · simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using k.slot (i-s.size)

def pick (a : Row) (xs : List Nat) : Row := (xs.map fun i => a[i]!).toArray

theorem Realizes.pick (h : Realizes args a s) (xs : List Nat) :
    Realizes args (pick a xs) ((xs.map (fun i => s[i]!)).toArray) := by
  refine ⟨by simp [Interleaving.pick], fun j => ?_⟩
  simp only [Interleaving.pick,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_map]
  cases xs[j]? with
  | none => rfl
  | some i => simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using h.slot i

def vacate (a : Row) (xs : List Nat) := xs.foldl (fun row i => row.set! i .empty) a

theorem Realizes.vacate (h : Realizes args a s) (xs : List Nat) :
    Realizes args (vacate a xs) (moveArgs s xs) := by
  induction xs generalizing a s with
  | nil => exact h
  | cons i xs ih => exact ih (h.put i (cell := .empty) rfl)

def install (parked : Row) (xs : List Nat) (row : Row) :=
  xs.zipIdx.foldl (fun s (i,j) => s.set! i row[j]!) parked

theorem Realizes.install (h : Realizes args a s) (xs : List Nat) (k : Realizes args b t) :
    Realizes args (install a xs b) (restoreArgs s xs t) := by
  unfold Interleaving.install restoreArgs
  generalize xs.zipIdx = writes
  induction writes generalizing a s with
  | nil => exact h
  | cons pair rest ih =>
    obtain ⟨i,j⟩ := pair
    exact ih (h.put i (k.slot j))

def reads (args : Slots) (r i : Nat) : Prop :=
  ∃ (pos : Nat) (v : ByteView), args[pos]! = some (.byteView v) ∧ covers v r i

def writes (row : Row) (args : Slots) (r i : Nat) : Prop :=
  ∃ (pos : Nat) (v : ByteView), row[pos]! = .bytes pos true ∧ args[pos]! = some (.byteView v) ∧ covers v r i

def Backed (args : Slots) (m : Memory) : Prop :=
  ∀ (i : Nat) v, args[i]! = some (.byteView v) → valid m v

theorem Backed.kept (held : Backed args m) (step : Confined allowed m n) : Backed args n :=
  fun i v h => step.valid (held i v h)

end Vive.Core.Reference.Interleaving
