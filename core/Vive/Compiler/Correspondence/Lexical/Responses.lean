-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Encoding

/-! An incoming logical packet determines the physical continuation.
    The first lane of each split row is its declared constructor
    ordinal. A raw return slot refers to its corresponding lane. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def Shape.options (s : Shape) : List (Option Row) := none :: s.rows.map some

def fitsReply : Option Row → Option Packet → Prop
  | none,none => True
  | some r,some ws => r.holds ws
  | _,_ => False

theorem published.reply (out : published i d value slots) : ∃ r ∈ d.options, fitsReply r value := by
  cases value with
  | none => exact ⟨none,by simp [Shape.options],True.intro⟩
  | some ws =>
    obtain ⟨r,hit,h⟩ := out.2 ws rfl
    exact ⟨some r,by simp [Shape.options,hit],h⟩

theorem fitsReply.width (h : fitsReply r v) : r.map List.length = v.map List.length := by
  cases r <;> cases v <;> first | rfl | exact congrArg some (Row.size h).symm | cases h

theorem fitsReply.flag (h : fitsReply r v) : r.isSome = v.isSome := by
  cases r <;> cases v <;> first | rfl | cases h


namespace Encoding

def tagged (c : Encoding) (s : Shape) := match c with
  | .packet => True
  | .split _ => ∀ r ∈ s.rows, ∀ (d : Domain), d ∈ r.head? → d = Domain.fixed d.lo

instance : Decidable (tagged c s) := by cases c <;> unfold tagged <;> infer_instance

private theorem known {r : Row} (fixed : ∀ d ∈ r.head?, d = .fixed d.lo) (ok : r.holds ws) :
    r.head?.map Domain.lo = ws.head? := by
  cases r <;> cases ws <;> first | rfl | contradiction | skip
  rename_i d ds w words
  have h : d.contains w := ok.1
  rw [fixed d rfl,Domain.fixed_iff] at h
  simp [h]

def options : Encoding → Shape → List (Option Row)
  | .packet,s => s.options
  | .split _,s => s.rows.map some

theorem reply {c : Encoding} (out : c.present i d value slots) (tags : c.tagged d) :
    ∃ r ∈ c.options d, fitsReply r value ∧ c.status r = c.flag value := by
  cases c with
  | packet =>
    obtain ⟨r,hit,ok⟩ := published.reply out
    exact ⟨r,hit,ok,ok.flag⟩
  | split s =>
    obtain ⟨⟨_,ws,rfl,_⟩,ranges⟩ := out
    obtain ⟨r,inside,holds⟩ := ranges ws rfl
    exact ⟨some r,List.mem_map.mpr ⟨r,inside,rfl⟩,holds,congrArg s.flag (known (tags r inside) holds)⟩

end Encoding

end Vive.Compiler.Correspondence.Lexical
