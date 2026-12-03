-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Broadcast.Round

/-! Published problems belong to current owners, and the last removed problem triggers a clearing notification. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

theorem Round.inventory (r : Round old out c u final_ v) : Inventory final_ final_.published := by
  rw [r.finished]
  exact Broadcast.inventory _

theorem Round.buffers (r : Round old out c u final_ v) : State.current final_ = State.current old := by
  rw [r.finished]
  exact r.revisited.same (from_server _) rfl

theorem Round.projected (r : Round old out c u final_ v) : final_.project = r.project := by
  have eq := congrArg Server.project r.finished
  exact eq.trans r.revisited.project

theorem Round.owner (r : Round old out c u final_ v) (opened : old.docs[key]? = some f) :
    ∃ g, final_.docs[key]? = some g ∧ outcome old final_.project c key f g := by
  obtain ⟨g,live,review⟩ := r.revisited.each (from_server _) rfl (once old)
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr opened) opened
  refine ⟨g,?_,?_⟩
  · rw [r.finished]; exact live
  · rw [r.projected]; exact review

theorem Round.marked (r : Round old out c u final_ v) : r.targets.contains uri ↔ needs old c uri := by
  have hit := r.revisited.marked (uri := uri)
  simpa only [touched_iff,Std.HashSet.mem_iff_contains,Std.HashSet.contains_empty,Bool.false_eq_true,false_or] using hit

def emitted (s : Server) (out : IO.FS.Stream) (uri : String) := ∃ a b, Returned (announce s out uri) a () b

/-- Publication follows both a changed report list and a rechecked
    open owner, even when that owner's list is empty. -/
theorem Round.sent (r : Round old out c u final_ v) (notify_ : needs old c uri ∨ differs old.published final_.published uri) :
    emitted final_ out uri := by
  have yes : wanted old.published final_ r.targets uri := by
    simp only [wanted,Bool.or_eq_true,r.marked]
    exact notify_
  exact r.stream.sent yes (queued yes)

theorem Round.rechecked (r : Round old out c u final_ v) (opened : old.docs[k]? = some f) (dirty : affected c k f) :
    emitted final_ out f.uri := r.sent (.inl ⟨k,f,opened,rfl,dirty⟩)

open Lean (toJson)

theorem notice (s : Server) (uri : String) :
    let p := (notification s uri).param
    p.getObjVal? "uri" = .ok (toJson uri) ∧ p.getObjVal? "diagnostics" = .ok (toJson (entries s.published uri)) ∧
    (p.getObjVal? "version" = .ok v ↔ ∃ f, s.findDoc uri = .ok f ∧ v = toJson f.version) := publication ..

private theorem empty_diff (js : Array Json) (h : js ≠ #[]) : (js != #[]) = true := by
  cases js with
  | mk xs => cases xs <;> first | contradiction | rfl

theorem Round.cleared (r : Round old out c u final_ v) (displayed : entries old.published uri ≠ #[])
    (none_ : ∀ j, ¬contributed final_ uri j) :
    emitted final_ out uri ∧ (notification final_ uri).param.getObjVal? "diagnostics" = .ok (.arr #[]) := by
  have nil_ := (r.inventory.clear).mpr none_
  refine ⟨r.sent (.inr ?_),?_⟩
  · simpa only [differs,nil_] using empty_diff _ displayed
  · rw [(notice final_ uri (v := .null)).2.1,nil_]
    rfl


end Broadcast

end ViveProofs.Diagnostics.Editor
