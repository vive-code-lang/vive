-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.TextViews
import ViveProofs.Libraries.Authored.Catalog.UTF16
import ViveProofs.Libraries.Authored.Characters

/-! Convert any validated UTF-8 view to its exact UTF-16
    sequence. Every emitted unit, cursor clone and size hint
    is justified by the corresponding selected worker. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace WideText
open Reference.Library
open UTF16 (Cursor)
variable (lib : Inventory files)
structure Family where
  init : Worker lib "utf8_str_encode_utf16" [] Catalog.TextViews.encoder
  next : Worker lib "utf16_encode_next" [] Catalog.UTF16.advance
  clone : Worker lib "utf16_encode_clone" [] Catalog.TextViews.clone
  hint : Worker lib "utf16_encode_size_hint" [] Catalog.UTF16.hint
def certify : Result (Family lib) := do
  let read n r := Worker.read lib n [] r
  return ⟨←read _ _,←read _ _,←read _ _,←read _ _⟩
structure UnitFamily where
  create : Worker lib "utf16_unit_from_word" [] Catalog.UTF16.create
  direct : Worker lib "utf16_unit_value" [] (Catalog.UTF16.read false)
  shared : Worker lib "utf16_unit_read" [] (Catalog.UTF16.read true)
def units : Result (UnitFamily lib) := do
  let read n r := Worker.read lib n [] r
  return ⟨←read _ _,←read _ _,←read _ _⟩
variable {lib}
open Collection.Laws (observed)
open UTF16.Units (n)
def word (r : Collection.Input) := Collection.index r UTF16.Units.n
def cast (r : Collection.Input) := observed r [Collection.bits n] 1 (if word r<65536 then some [UTF16.unit (word r)] else none)
def reading (r : Collection.Input) (ref_ : Bool) :=
  observed (UTF16.Units.encode r (word r)) [UTF16.Units.source ref_] 1 (some [.word (word r).toUInt64])
theorem UnitFamily.roundTrip (f : UnitFamily lib) (r : Collection.Input) :
    f.create.runs (cast r) ∧ (word r<65536 → f.direct.runs (reading r false) ∧ f.shared.runs (reading r true)) := by
  refine ⟨?_,fun fit=>⟨?_,?_⟩⟩
  · unfold cast word; rw [←UTF16.Units.cast_eq]; exact f.create.executes r
  · unfold reading; rw [←UTF16.Units.recovered r fit]; exact f.direct.executes _
  · unfold reading; rw [←UTF16.Units.recovered r fit]; exact f.shared.executes _

structure At (a : Family lib) (s : Cursor) : Prop where
  next : a.next.runs s.spec
  clone : a.clone.runs s.clone
  hint : a.hint.runs (UTF16.Hint.spec s)
  bounds : s.low≤s.sequence.length ∧ s.sequence.length≤s.high
  emitted : s.item=s.sequence.head? ∧ s.step.sequence=s.sequence.tail
theorem Family.events (a : Family lib) (s : Cursor) : At a s :=
  ⟨a.next.executes _,by rw [←s.cloned]; exact a.clone.executes _,a.hint.executes _,s.bounds,s.complete⟩
structure Encoding (a : Family lib) (s : UTF8.Characters.Cursor) : Prop where
  open_ : a.init.runs (Cursor.opening s)
  state : ∀ k, At a ((Cursor.start s).after k)
  yielded : ∀ k, (Cursor.start s).emitted k=(UTF16.units s.letters).take k
  pending : ∀ k, ((Cursor.start s).after k).sequence=(UTF16.units s.letters).drop k
theorem Family.convert (f : Family lib) (v : UTF8.Views.Fits .string r) (clean : UTF8.Views.valid .string r) :
    ∃ s, Characters.original r s ∧ Encoding f s := by
  obtain ⟨s,h⟩ := UTF8.Characters.start v clean
  refine ⟨s,h,?_,fun _ => f.events _,(Cursor.start s).prefix_,(Cursor.start s).suffix⟩
  rw [←Cursor.opened]; exact f.init.executes _
end WideText

end ViveProofs.Libraries.Authored
