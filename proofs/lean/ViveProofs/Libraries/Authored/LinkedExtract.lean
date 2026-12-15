-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Linked

/-! The public extraction family checks every boundary of an
    ordered filter-map, including early close and recovery
    during a suspended visit. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core Reference.Library.Collection

namespace Linked
open Reference.Library.Collection.Linked
variable {lib : Inventory files}
structure Filter (lib : Inventory files) (ty : Ty) where
  create : Worker lib "list_extract_if" [ty] (.ofCounted Methods.Linked.Filtering.make)
  next : Worker lib "list_extract_next" [ty] (.ofCounted (Methods.Linked.Mutable.inspect true))
  keep : Worker lib "list_extract_keep" [ty] (.ofCounted Methods.Linked.Mutable.keep)
  take : Worker lib "list_extract_take" [ty] (.ofCounted Methods.Linked.Filtering.take)
  close : Worker lib "list_extract_close" [ty] (.ofCounted Methods.Linked.Filtering.close)
  give : Worker lib "list_visit_close" [ty] (.ofCounted Methods.Linked.Mutable.close)
  recover : Worker lib "list_cursor_close" [ty] (.ofCounted Methods.Linked.leave)
def filter (lib : Inventory files) (ty : Ty) : Result (Filter lib ty) := do
  let create ← Worker.read lib _ [ty] _
  let next ← Worker.read lib _ [ty] _
  let keep ← Worker.read lib _ [ty] _
  let take ← Worker.read lib _ [ty] _
  let close ← Worker.read lib _ [ty] _
  let give ← Worker.read lib _ [ty] _
  let recover ← Worker.read lib _ [ty] _
  return ⟨create,next,keep,take,close,give,recover⟩

namespace Filter
variable (w : Filter lib ty)
theorem actual : Extract.family w.next.runs w.keep.runs w.take.runs := by
  refine ⟨?_,?_,w.take.executes⟩
  · intro s; rw [←Extract.opening]; exact w.next.executes _
  · intro s v; rw [←Extract.give]; exact w.keep.executes _
def calls (r : Full) (f : Extract.Filter) (n : Nat) :=
  let scan := Extract.start r
  let final := Extract.walk scan f n
  w.create.runs (Extract.make r) ∧
    Extract.History w.next.runs w.keep.runs w.take.runs f scan n final (Extract.yielded r.items f n) ∧
    w.close.runs (Extract.close final)
theorem history (r : Full) (f : Extract.Filter) (n : Nat) : w.calls r f n :=
  ⟨w.create.executes r,Extract.executes w.actual _ _ _,w.close.executes _⟩
theorem stop (r : Full) (f : Extract.Filter) (n : Nat) :
    let out := Extract.result r f n
    w.calls r f n ∧ out.arena.Represents ((r.items.take n).filterMap (Extract.updated f) ++ r.items.drop n) ∧
      out.mem=r.mem := by
  have rep := (Extract.result r f n).represents
  rw [Extract.survivors] at rep
  exact ⟨w.history _ _ _,rep,Extract.keeps_memory _ _ _⟩
theorem complete (r : Full) (f : Extract.Filter) (h : r.items.length ≤ n) :
    w.calls r f n ∧ (Extract.result r f n).arena.Represents (r.items.filterMap (Extract.updated f)) := by
  have b := (Extract.result r f n).represents
  rw [Extract.all _ _ h] at b
  exact ⟨w.history _ _ _,b⟩
theorem suspended (s : Extract.Scan) (h : s.todo=x::xs) (v : Reference.Value) :
    let u := Extract.acquire s x xs h
    w.next.runs (Extract.inspect s) ∧ w.give.runs (Extract.resume u v) ∧
      w.recover.runs (Cursor.leave (u.retained v)) ∧
      (u.retained v).arena.Represents (s.prior ++ x.set v::xs) := by
  refine ⟨w.actual.1 s,?_,w.recover.executes _,(Extract.acquire s x xs h).updated v⟩
  rw [←Extract.stop]; exact w.give.executes _
end Filter
end Linked

end ViveProofs.Libraries.Authored
