-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Parts

/-! The incremental scan buffers literal spans until a substitution.
    Its result is exactly the left-to-right sequence of scalar
    copies and replacements in the placeholder grammar. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.Assembly (scan parameter?)
open Diagnostics.Substitution (Segment emit append)
open Text (Suffix width)

namespace Assembly

@[simp] theorem length_braces (name : String) : (braces name).length = name.length + 2 := by
  simp [braces,String.length]

private theorem Hole.live (h : Hole xs name cs) (at_ : Suffix source pos xs) : pos < source.utf8ByteSize := by
  rw [h.2] at at_
  exact at_.inside

private theorem Hole.take (h : Hole xs name cs) (at_ : Suffix source pos xs) :
    parameter? source ⟨pos⟩ = some (name,⟨pos+width (braces name)⟩) :=
  (parameter_iff at_).mpr ⟨_,h,rfl⟩

theorem Parts.run (h : Parts path line env col raw result) (src : Suffix source i (before ++ raw)) (out : ExpandedRow) :
    scan path source line env ⟨i⟩ ⟨i+width before⟩ col out =
      result.map (fun xs => xs.foldl emit (append out before)) := by
  induction h generalizing i before out with
  | end_ =>
    have stop := src.advance.empty
    rw [scan,dif_neg (by simp [stop]),show source.endPos = ⟨i+width before⟩ from String.Pos.ext stop.symm,src.extract]
    rfl
  | @literal c cs at_ res plain _ ih =>
    have here := src.advance
    have no : parameter? source ⟨i+width before⟩ = none := by rw [parameter_eq here,plain_iff.mpr plain]; rfl
    have field : Suffix source i ((before++[c]) ++ cs) := by simpa using src
    have shift : source.next ⟨i+width before⟩ = ⟨i+width (before++[c])⟩ := by
      apply String.Pos.ext; simp [here.next,Nat.add_assoc]
    rw [scan,dif_pos here.inside,no,shift,ih field out]
    cases res <;> simp [Except.map,emit]
  | @parameter xs name cs value_ k res hole bound _ ih =>
    let stop := i+width before+width (braces name)
    have here := src.advance
    have tail : Suffix source stop ([] ++ cs) := (hole.2 ▸ here).advance
    let changed := (append out before).replace (braces name).length value_
    have next_ := ih tail changed
    simp only [Text.width_nil,Nat.add_zero,Diagnostics.Substitution.append_nil] at next_
    rw [scan,dif_pos (hole.live here),hole.take here]
    dsimp only
    rw [bound.result]
    simp only [bind,Except.bind,src.extract,←length_braces]
    rw [Nat.add_assoc k name.length 2,←length_braces]
    change scan _ _ _ _ ⟨stop⟩ ⟨stop⟩ _ changed = _
    rw [next_]
    cases res <;> rfl
  | invalid hole bad =>
    rw [scan,dif_pos (hole.live src.advance),hole.take src.advance]
    dsimp only
    rw [bad.result]
    rfl

theorem scan_iff (src : Suffix source pos raw) :
    scan path source line env ⟨pos⟩ ⟨pos⟩ col out = got ↔
      ∃ parts, Parts path line env col raw parts ∧ got = parts.map (·.foldl emit out) := by
  have run {parts} (h : Parts path line env col raw parts) :
      scan path source line env ⟨pos⟩ ⟨pos⟩ col out = parts.map (·.foldl emit out) := by
    simpa using h.run (before:=[]) src out
  constructor
  · rintro rfl
    obtain ⟨parts,h⟩ := Parts.exists (path:=path) (line:=line) (env:=env) raw col
    exact ⟨parts,h,run h⟩
  · rintro ⟨_,h,rfl⟩; exact run h

end Assembly

end ViveProofs.Parser.Family
