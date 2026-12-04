-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.Checks

/-!
# Order of native publication calls

History lists the latest turn first. A reader's grant identifies an
earlier successful acquire on its own lane and a still earlier
signal for that exact payload. Each intervening turn belongs to
a different child of an enclosing scope.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

inductive Access (lane : Path) (n : Nat) : List Mark → Prop where
  | grant (same : e.lane = lane) (hit : e.acquired = some n)
      (signal : ∃ f ∈ es, f.wake = some n) : Access lane n (e::es)
  | park (separate : diverges lane e.lane) (held : Access lane n es) : Access lane n (e::es)

theorem Access.events (ok : Access lane n es) :
    ∃ later acq prior, es = later ++ acq::prior ∧ (∀ e ∈ later, diverges lane e.lane) ∧
      acq.lane = lane ∧ acq.acquired = some n ∧ ∃ pub ∈ prior, pub.wake = some n := by
  induction ok with
  | grant same did signal => exact ⟨[],_,_,rfl,by simp,same,did,signal⟩
  | @park _ e apart _ ih =>
    obtain ⟨xs,a,ys,rfl,away,rest⟩ := ih
    exact ⟨e::xs,a,ys,rfl,by simpa using And.intro apart away,rest⟩

def Allowed (e : Mark) (es : List Mark) :=
  e.cmd = .read → ∃ n, e.before.first = some n ∧ Access e.lane n es

inductive Ordered : List Mark → Prop where
  | empty : Ordered []
  | next (allowed : Allowed e es) (last : Ordered es) : Ordered (e::es)

theorem Ordered.read (ok : Ordered (xs ++ e::ys)) : Allowed e ys := by
  induction xs with
  | nil => cases ok; assumption
  | cons _ _ ih => cases ok with | next _ prev => exact ih prev

theorem records (f : Mark → Option Nat) (e : Mark) (es : List Mark) :
    (e::es).filterMap f = (f e).toList ++ es.filterMap f := by
  simp only [List.filterMap_cons]
  cases f e <;> rfl

end Vive.C.Service.Body.Scheduling.Publishing
