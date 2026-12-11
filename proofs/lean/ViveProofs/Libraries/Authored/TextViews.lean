-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.TextViews
import Vive.Core.Reference.Library.UTF8.Views.Nested

/-! The selected byte and string view interfaces return valid UTF-8
    substrings and byte reads at relative positions in the
    original backing. The same result holds at each nested view. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace TextViews
open Reference.Library
open UTF8.Views
open Collection (Input index bits)
open Catalog.TextViews (familyName)
variable (lib : Inventory files) (kind : Form)
abbrev Method (n : String) (r : Rule) := Worker lib (familyName kind++n) [] r
structure Family where
  length : Method lib kind "len" (Catalog.TextViews.count kind)
  empty : Method lib kind "is_empty" (Catalog.TextViews.empty kind)
  check : Method lib kind "is_char_boundary" (Catalog.TextViews.checkView kind)
  read : Method lib kind "byte" (Catalog.TextViews.readView kind)
  part : Method lib kind "get" (Catalog.TextViews.sub kind)
  both : Method lib kind "split_at_checked" (Catalog.TextViews.split kind)
def certify : Result (Family lib kind) := do
  let get n rule := Worker.read lib (familyName kind++n) [] rule
  return ⟨← get _ _,← get _ _,← get _ _,← get _ _,← get _ _,← get _ _⟩
structure Borrowed where
  init : Worker lib "utf8_from_bytes" [] Catalog.TextViews.create
  views : Family lib .borrowed
def borrowed : Result (Borrowed lib) := do
  return ⟨← Worker.read lib _ [] _,← certify lib .borrowed⟩

variable {lib kind} (a : Family lib kind) (r : Input)
local notation "i" => index r Plan.pos
local notation "lo" => index r Plan.low
local notation "hi" => index r Plan.high
def fields {kind : Form} : List Collection.Term := Plan.args kind ++ [bits Plan.pos]
structure Access (r : Input) : Prop where
  check_ : a.check.runs (expected r (fields (kind:=kind)) (accepted kind r (index r Plan.pos)))
  byte_ : a.read.runs (Collection.Laws.observed r (fields (kind:=kind)) 1
    (byteResult (sequence kind r) (count r) (index r Plan.pos)))
  part_ : a.part.runs (Collection.Laws.observed r (Plan.args kind++[bits Plan.low,bits Plan.high]) 1
    (if admits kind r (index r Plan.low) (index r Plan.high) then some [interval r (index r Plan.low) (index r Plan.high)] else none))
  split_ : a.both.runs (Collection.Laws.observed r (fields (kind:=kind)) 2
    (if accepted kind r (index r Plan.pos) then some (pieces r (index r Plan.pos)) else none))
theorem Family.access (a : Family lib kind) (v : Fits kind r) : Access a r := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold fields; rw [←UTF8.Views.check v]; exact a.check.executes _
  · unfold fields; rw [←UTF8.Views.read_view v]; exact a.read.executes _
  · rw [←UTF8.Views.sub v]; exact a.part.executes _
  · unfold fields; rw [←UTF8.Views.split v]; exact a.both.executes _
structure CheckedView (r : Input) : Prop where
  fitted : Fits kind r
  clean : valid kind r
  access : Access a r
theorem CheckedView.parts (h : CheckedView a r) (n : Nat) :
    let bytes := sequence kind r
    let len := count r
    accepted kind r n ↔ n≤len ∧ UTF8.Clean bytes n ∧ UTF8.Clean (UTF8.next bytes n) (len-n) :=
  h.fitted.parts h.clean
theorem CheckedView.child (h : CheckedView a r) (ok : admits kind r lo hi) :
    CheckedView a (rebase r lo hi) ∧
      sequence kind (rebase r lo hi)=UTF8.next (sequence kind r) lo ∧ count (rebase r lo hi)=hi-lo := by
  have v := h.fitted.nested ok
  have clean := h.clean
  refine ⟨⟨v,?_,a.access _ v⟩,nested_data h.fitted ok⟩
  simpa [valid,rebase] using clean
theorem Borrowed.opened (a : Borrowed lib) (x : UTF8.Request) :
    a.init.runs (Borrow.spec x) ∧ ((Borrow.spec x).ok ↔ UTF8.Clean x.data x.len) ∧
      ((Borrow.spec x).ok → CheckedView a.views (full .borrowed (Borrow.source x))) := by
  refine ⟨a.init.executes _,Borrow.accepts _,fun ok => ?_⟩
  obtain ⟨v,clean⟩ := Borrow.fitted x ok
  exact ⟨v,by simpa [valid,full] using clean,a.views.access _ v⟩
end TextViews

end ViveProofs.Libraries.Authored
