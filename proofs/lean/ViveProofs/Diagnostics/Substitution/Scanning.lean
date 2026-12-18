-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Substitution.Tokens
import ViveProofs.Text.Prefix

/-! VC-018. Describe a whole template row as the sequence of literal
    spans and named substitutions that the real scanner consumes. -/
namespace ViveProofs.Diagnostics.Substitution
open Vive.Surface.Frame Vive.Surface.Frame.Substitution ViveProofs.Text

private theorem shorter (q : Qualifier) (env : Bindings) (c : Char) (cs : Chars) :
    ((c :: cs).drop (token q env c cs locals label?).original.length).length < (c :: cs).length := by
  have ne : (token q env c cs locals label?).original.length ≠ 0 := by simpa using (consumes (locals:=locals) (label?:=label?) q env c cs).1
  simp [List.length_drop]
  omega

def parts (env : Bindings) (xs : Chars) (q : Qualifier := .bare) (locals : Option LocalRow := none)
    (label? : Option Nat := none) : List Segment :=
  match xs with
  | [] => []
  | c :: cs =>
    let seg := token q env c cs locals label?
    let next := q.after c fun _ => String.mk seg.original
    seg :: parts env ((c::cs).drop seg.original.length) next locals label?
termination_by xs.length
decreasing_by all_goals subst_vars; apply shorter

private theorem rest (h : (source : Chars) <+: xs) : source ++ xs.drop source.length = xs := by
  obtain ⟨_,rfl⟩ := h
  simp

theorem parts_source (env : Bindings) (xs : Chars) (q : Qualifier := .bare) : (parts env xs q locals label?).flatMap Segment.original = xs := by
  cases xs with
  | nil => simp [parts]
  | cons c cs =>
    rw [parts,List.flatMap_cons,parts_source env _ (_ : Qualifier)]
    exact rest (consumes (locals:=locals) (label?:=label?) q env c cs).2
termination_by xs.length
decreasing_by all_goals subst_vars; apply shorter

theorem parts_symbol (env : Bindings) (xs : Chars) (member : seg ∈ parts env xs q locals label?) (bind : seg.value? = some v) :
    Replaced env seg.original v := by
  cases xs with
  | nil => simp [parts] at member
  | cons c cs =>
    rw [parts,List.mem_cons] at member
    rcases member with rfl|later
    · exact symbol q env c cs bind
    · exact parts_symbol env _ later bind
termination_by xs.length
decreasing_by all_goals subst_vars; apply shorter

def append (out : ExpandedRow) (cs : Chars) := {out with text := out.text ++ String.mk cs}

@[simp] theorem append_nil (out : ExpandedRow) : append out [] = out := by
  cases out with | mk text origin =>
    unfold append; congr 1
    apply String.ext
    exact List.append_nil text.data

@[simp] theorem append_append (out : ExpandedRow) (left right : Chars) :
    append (append out left) right = append out (left ++ right) := by
  unfold append
  congr 1
  apply String.ext
  exact List.append_assoc out.text.data left right

def emit (out : ExpandedRow) (part : Segment) :=
  match part.value? with
  | none => append out part.original
  | some v => out.replace part.original.length v

private theorem scanning (q : Qualifier) (env : Bindings) (before xs : Chars) (input : Suffix s i (before ++ xs)) (out : ExpandedRow) :
    scan s env ⟨i⟩ ⟨i + width before⟩ out q = (parts env xs q out.origin.fragment out.origin.role.label?).foldl emit (append out before) := by
  have here := input.advance
  cases xs with
  | nil =>
    rw [scan.eq_1,dif_neg (by simp [here.empty]),parts,List.foldl_nil]
    have stop : s.endPos = ⟨i + width before⟩ := String.Pos.ext here.empty.symm
    rw [stop,input.extract]
    rfl
  | cons c cs =>
    let head := token q env c cs out.origin.fragment out.origin.role.label?
    let next := q.after c fun _ => String.mk head.original
    let tail := (c::cs).drop head.original.length
    let j := i + width before
    have cut : head.original ++ tail = c :: cs := rest (consumes (locals:=out.origin.fragment) (label?:=out.origin.role.label?) q env c cs).2
    have both : Suffix s i ((before ++ head.original) ++ tail) := by rwa [List.append_assoc,cut]
    have more : Suffix s (j + width head.original) ([] ++ tail) := by
      simpa [j,Nat.add_assoc] using both.advance
    rw [scan.eq_1,dif_pos here.inside,step_eq q env here,here.char,parts,List.foldl_cons]
    have tokenText : Suffix s j (head.original ++ tail) := by rwa [cut]
    dsimp only [Segment.atByte]
    rw [tokenText.extract]
    change (match head.value?.map (fun val => (head.original.length,val)) with
      | none => scan s env ⟨i⟩ ⟨j + width head.original⟩ out next
      | some (len,val) => scan s env ⟨j + width head.original⟩ ⟨j + width head.original⟩
          (({out with text := out.text ++ s.extract ⟨i⟩ ⟨i + width before⟩} : ExpandedRow).replace len val) next) =
        (parts env tail next out.origin.fragment out.origin.role.label?).foldl emit (emit (append out before) head)
    rw [input.extract]
    cases bound : head.value? with
    | none =>
      have go := scanning next env (before ++ head.original) tail both out
      simpa [emit,bound,j,Nat.add_assoc] using go
    | some value =>
      have go := scanning next env [] tail more ((append out before).replace head.original.length value)
      simpa [emit,bound] using go
termination_by xs.length
decreasing_by all_goals subst_vars; apply shorter

theorem scan_eq (s : String) (env : Bindings) (out : ExpandedRow) :
    scan s env 0 0 out q = (parts env s.data q out.origin.fragment out.origin.role.label?).foldl emit out := by
  simpa using scanning q env [] _ (Suffix.start s) out

theorem scan_from (s : String) (env : Bindings) (out : ExpandedRow) (n : Nat) :
    scan s env 0 (s.toSubstring.nextn n 0) out q =
      (parts env (s.data.drop n) q out.origin.fragment out.origin.role.label?).foldl emit (append out (s.data.take n)) := by
  have input : Suffix s 0 (s.data.take n ++ s.data.drop n) := by simpa using Suffix.start s
  have widthEq : s.toSubstring.nextn n 0 = ⟨0 + width (s.data.take n)⟩ := (Suffix.start s).taken n
  rw [widthEq]
  simpa using scanning q env _ _ input out

end ViveProofs.Diagnostics.Substitution
