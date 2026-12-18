-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Source
import Vive.Compiler.Package.Normalized.Declarations
import ViveProofs.Packages.Codec.Worker
import ViveProofs.Packages.Codec.Normalize
import ViveProofs.CoreSyntax.Call.Normalize
import ViveProofs.Text.Split

namespace ViveProofs.Packages.Codec
open Lean (fromJson? toJson Json)
open Vive.Source

variant_codec SlotMode
payload_codec SlotMode
record_codec Formal
record_codec TaskObservation
record_codec LabelDuties
variant_codec Field
record_codec Exit
attribute [local simp] lookup_optional optional_default List.lookup_append
instance : Roundtrip Transfers where
  restored x := by
    change Transfers.ofList <$> (fromJson? (toJson x.names) : Except String (List String)) = .ok x
    rw [Roundtrip.restored]
    obtain ⟨_,_,rfl⟩ := x
    rfl
record_codec LogicalCall
payload_codec LogicalCall
record_codec Signature
payload_codec Signature
private instance {α} [Lean.ToJson α] [Lean.FromJson α] [Roundtrip α] : Roundtrip (Thunk α) where
  restored x := by
    change Thunk.pure <$> (fromJson? (toJson x.get) : Except String α) = .ok x
    rw [Roundtrip.restored]
    exact congrArg Except.ok (Thunk.ext rfl)
record_codec WorkerBody
payload_codec WorkerBody
record_codec WorkerSite
payload_codec WorkerSite
record_codec ScopedPlace
record_codec Procedure
payload_codec Procedure
variant_codec TableType
payload_codec TableType
variant_codec WordArithmetic
payload_codec WordArithmetic
private theorem words (mode : ArithmeticMode) :
    mode.text.splitOn " " =
      mode.word.text :: (if mode.ambient then ["ambient"] else []) := by
  obtain ⟨w,a⟩ := mode
  cases a
  · cases w <;> exact (Text.splitOn_one _ ' ').mpr ⟨rfl,by decide⟩
  · cases w <;> exact (Text.splitOn_two _ ' ').mpr ⟨rfl,by decide,by decide⟩

instance : Roundtrip ArithmeticMode := ⟨fun mode => by
  have parse : ArithmeticMode.parse? (mode.text.splitOn " ") = some mode := by
    rw [words]
    obtain ⟨w,a⟩ := mode
    cases w <;> cases a <;> rfl
  simp [fromJson?,toJson,Lean.Json.getStr?,parse,pure,Except.pure,bind,Except.bind]⟩
payload_codec ArithmeticMode

export Vive.Compiler.Package.Normalized (line declaration header text)

theorem read_line : Reconstruct line := by intro x; unfold line; restore_fields
private theorem lines (xs : Array Line) : fromJson? (toJson xs) = .ok (xs.map line) := read_line.array xs
private theorem firstLine (x : Line) : fromJson? (toJson x) = .ok (line x) := read_line x

attribute [local simp] lines firstLine
theorem read_declaration : Reconstruct declaration := by intro x; unfold declaration; restore_fields
private theorem declarations (xs : Array Declaration) : fromJson? (toJson xs) = .ok (xs.map declaration) := read_declaration.array xs

attribute [local simp] declarations
theorem read_header : Reconstruct header := by intro x; unfold header; restore_fields

theorem line_stable (ln : Line) : line (line ln) = line ln := rfl
theorem declaration_stable (d : Declaration) : declaration (declaration d) = declaration d := by
  simp [declaration,Array.map_map,Function.comp_def,line_stable]
theorem header_stable (m : Module) : header (header m) = header m := by
  simp [header,Array.map_map,Function.comp_def,declaration_stable]

def Textual (ln : Line) := ∃ ws, ln.content = .text ws
theorem line_exact (ln : Line) : line ln = ln ↔ Textual ln := by
  constructor
  · intro eq
    exact ⟨_,(congrArg Line.content eq).symm⟩
  · obtain ⟨n,c,f,k⟩ := ln
    rintro ⟨ws,rfl⟩; rfl

theorem line_call {x : Line} (h : x.content = Instruction.ofWords ws) : (line x).content.call? = x.content.call? := by
  unfold line Line.words; rw [h]
  exact (CoreSyntax.Call.words_normalize ws).trans (CoreSyntax.Call.call_normalize ws).symm

private theorem flag (b : Bool) (name key : String) :
    (if b then [(name,toJson true)] else []).reverse.lookup key =
      if key = name then if b then some (toJson true) else none else none := by
  have eq : (if b then [(name,toJson true)] else []) = Json.opt name (if b then some true else none) := by
    cases b <;> rfl
  rw [eq,lookup_optional]; cases b <;> simp

attribute [local simp] lookup_optional optional_default List.lookup_append flag

theorem read_text : Reconstruct text := by
  intro x
  unfold text
  restore_fields
  by_cases plain : x.priorities = [] <;>
  by_cases absent : x.issuers = #[] <;> cases h : x.keySnapshot <;> cases g : x.requiresSpawn <;>
    simp [List.lookup_cons,Roundtrip.restored,read_optional,h,g,absent,plain] <;> rfl

theorem text_stable (x : Vive.Core.Line) : text (text x) = text x := rfl
theorem text_call {x : Vive.Core.Line} (h : x.content = Vive.Source.Instruction.ofWords ws) :
    (text x).content.call? = x.content.call? := by
  unfold text Vive.Core.Line.words; rw [h]
  exact (CoreSyntax.Call.words_normalize ws).trans (CoreSyntax.Call.call_normalize ws).symm

theorem line_fixed : Fixed line := by
  intro j x ok
  unpack_read ok
  rfl

theorem declaration_fixed : Fixed declaration := by
  intro j x ok
  unpack_read ok
  unfold declaration
  congr 1
  · apply Fixed.field line_fixed; assumption
  · apply Fixed.field line_fixed.array; assumption

theorem header_fixed : Fixed header := by
  intro j x ok
  unpack_read ok
  unfold header
  congr 1
  apply Fixed.field declaration_fixed.array; assumption

theorem text_fixed : Fixed text := by
  intro j x ok
  unpack_read ok
  rfl

end ViveProofs.Packages.Codec
