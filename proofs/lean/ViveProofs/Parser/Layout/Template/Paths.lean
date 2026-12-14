-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Paths
import ViveProofs.Text.Scan

/-! A selected component beginning with `<` ends after that one byte.
    Splitting a row cannot introduce the lexer’s end marker. -/
namespace ViveProofs.Parser.Layout.Template.Selector
open Vive.Surface
open Frame.Selector (inName parts endAt)

private theorem openMark (h : Text.Suffix s k cs)
    (eq : String.extract.go₁ cs ⟨k⟩ ⟨i⟩ ⟨j⟩ = '<' :: tail) :
    ∃ rest, Text.Suffix s i ('<' :: rest) := by
  induction cs generalizing k with
  | nil => simp [String.extract.go₁] at eq
  | cons c cs ih =>
    rw [String.extract.go₁] at eq
    split at eq
    · rename_i hit
      cases String.Pos.mk.inj hit
      rw [String.extract.go₂] at eq
      split at eq
      · contradiction
      · cases (List.cons.inj eq).1
        exact ⟨_,h⟩
    · exact ih h.tail eq

private theorem component (s : String) (i : Nat) (live : i < s.utf8ByteSize) :
    s.extract ⟨i⟩ ⟨(endAt s i live).val⟩ ≠ "<eof>" := by
  intro eq
  have more := (endAt s i live).property
  have read := congrArg String.toList eq
  simp only [String.extract,if_neg (Nat.not_le.mpr more)] at read
  obtain ⟨tail,h⟩ := openMark (Text.Suffix.start s) read
  have stop : (endAt s i live).val = i+1 := by
    simp +decide [endAt,Id.run,h.getByte,h.scan,inName,Lexer.Offset.first]
  rw [stop] at eq
  have single := Text.Suffix.extract (xs := ['<']) (ys := tail) h
  change s.extract ⟨i⟩ ⟨i+1⟩ = "<" at single
  rw [single] at eq
  contradiction

structure Selected (t u : Token) : Prop where
  site : u.toSite = t.toSite
  role : u.role = t.role ∨ ∃ ty, u.role = .integer ty
  marker : u.text = "<eof>" → t.text = "<eof>"

private theorem selected (t : Token) (s : String) (role : TokenRole) (i : Nat) (out : List Token)
    (first : role = t.role ∨ ∃ ty, role = .integer ty) :
    (∀ u ∈ out, Selected t u) → ∀ u ∈ parts t s role i out, Selected t u := by
  fun_induction parts t s role i out with
  | case1 k acc live next txt token ih =>
    intro ok
    rw [parts,dif_pos live]
    apply ih
    intro a mem
    rcases List.mem_cons.mp mem with rfl | rest
    · refine ⟨rfl,?_,fun eq => False.elim (component s k live eq)⟩
      dsimp only [token]
      split
      · exact first
      · exact .inl rfl
    · exact ok _ rest
  | case2 k acc done =>
    rw [parts,dif_neg done]
    simp

theorem part (mem : u ∈ Frame.selectorParts t) : Selected t u := by
  unfold Frame.selectorParts at mem
  dsimp only at mem
  split at mem
  · have parsed (text : String) (role : TokenRole)
        (hit : u ∈ (if text.front.isDigit then [{t with text, role}] else parts t text role 0 []))
        (first : role = t.role ∨ ∃ ty, role = .integer ty) : Selected t u := by
      split at hit
      · obtain rfl := List.mem_singleton.mp hit
        refine ⟨rfl,first,?_⟩
        change text = "<eof>" → _
        rintro rfl
        contradiction
      · exact selected _ _ _ _ _ first (by simp) _ hit
    apply parsed _ _ mem
    split <;> simp
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,.inl rfl,id⟩

private theorem push_all (xs : List Token) (out : Array Token) :
    (xs.foldl Array.push out).toList = out.toList ++ xs := by
  induction xs generalizing out with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih]; simp

theorem split_order (ts : Array Token) :
    (Frame.splitOperands ts).toList = ts.toList.flatMap Frame.selectorParts := by
  have step (xs : List Token) (out : Array Token) :
      (xs.foldl (fun acc t => (Frame.selectorParts t).foldl Array.push acc) out).toList =
        out.toList ++ xs.flatMap Frame.selectorParts := by
    induction xs generalizing out with
    | nil => simp
    | cons t ts ih => rw [List.foldl_cons, ih, push_all]; simp
  unfold Frame.splitOperands
  rw [← Array.foldl_toList, step]
  rfl

theorem operands {ts : Array Token} (ok : ∀ t ∈ ts.toList, t.text ≠ "<eof>") :
    ∀ t ∈ (Frame.selectOperands ts).toList, t.text ≠ "<eof>" := by
  unfold Frame.selectOperands
  split
  · rw [split_order]
    intro t hit
    obtain ⟨s,mem,selected⟩ := List.mem_flatMap.mp hit
    exact fun eq => ok s mem ((part selected).marker eq)
  · exact ok

end ViveProofs.Parser.Layout.Template.Selector
