-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Workers
import Vive.Core.Reference.Library.VisitLines.Score.Trace

/-! Check both emitted paths of the weight callback, including the underlying closure worker and its updates through a pointer to a captured field. The concrete worker exactly matches the source handler for all row counters, limits and byte descriptors. -/
namespace Vive.C.Callback.Lines

open Workers (Cell Path Term)
open Core.Reference (ByteView)
open Core.Reference.Library.VisitLines.Score (Config)
open Core.Reference.Library

def fields (c : Config) (limit rows : W) : Workers.Slots W V :=
  if c.reversed then [.word rows,.word limit] else [.word limit,.word rows]

theorem captures (c : Config) (limit rows : UInt64) :
    state (some (c.capture limit rows)) = fields c limit rows := by
  unfold fields Config.capture
  split <;> rfl

def weightPath (c : Config) (l : Port u sym s t) (ok : Bool) : Path :=
  let limit := Term.cell 0
  let rows := Term.cell 1
  let length := Term.length 0
  let next := Term.plus rows (.word c.step)
  let before_ := args (fields c limit rows) 0
  let after_ := if ok then args (fields c limit next) 0 (some (.times length next)) else before_
  ⟨t.worker,modes l.alias 2,before_,some ⟨.le,length,limit,ok⟩,none,⟨.ofBool ok,after_⟩⟩

structure Weigh (c : Config) (l : Port u sym s t) : Prop where
  frame : Frame l 2
  yes : (weightPath c l true).check (Workers.program u)
  no : (weightPath c l false).check (Workers.program u)

instance : Decidable (Weigh c l) := decidable_of_iff' _
  ⟨fun h => And.intro h.frame (And.intro h.yes h.no),fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

open VisitLines.Score (update value fits reply)
section
variable {c : Config} {l : Port u sym s t} (h : Weigh c l) (enough : Ready u n)
include h enough

theorem Weigh.exec (part : ByteView) (ok : Bool) (test : fits limit part = ok) (rows : UInt64) :
    Workers.invoke u Workers.pure_ n t.worker (modes l.alias 2) (args (fields c limit rows) (descriptor part)) =
      some ⟨⟨.ofBool ok,args (fields c limit (VisitLines.Score.update c ok rows)) (descriptor part) (value c ok rows part)⟩,[]⟩ := by
  let p := weightPath c l ok
  let env := Workers.point (descriptor part) [limit,rows]
  have guard_ : Workers.Valid env p.side := by
    intro t ht
    cases ht
    exact test
  have code : p.check (Workers.program u) := by cases ok <;> first | exact h.yes | exact h.no
  have ran := p.exec code guard_ (host := Workers.pure_) (by simp [Workers.Supplies,p,weightPath]) enough
  rcases c with ⟨r,start,step⟩
  cases r <;> cases ok <;> exact ran

theorem Weigh.matches (part : ByteView) (ok : Bool) (test : fits limit part = ok) (rows : UInt64) :
    Matches (machine u n t.worker) state l.image.signature.exceptional (VisitLines.Score.note c limit rows part ok) := by
  have same : (fields c limit rows : State).length = (fields c limit (VisitLines.Score.update c ok rows) : State).length := by
    unfold fields
    split <;> rfl
  have ev := h.frame.call same (h.exec enough part ok test rows)
  constructor
  · simp only [VisitLines.Score.note,reply,retained,captures]
    cases ok <;> exact ev
  · cases ok <;> intro impossible <;> cases impossible

theorem Weigh.corresponds (q_ : VisitLines.Score.Handler c p q) (room : q_.bound ≤ fuel) (parts : List ByteView)
    (ran : VisitLines.issue (VisitLines.invoke p policy q fuel) (c.capture lim rows) mem sum parts = .ok j) :
    l.corresponds (machine u n) state j := by
  induction parts generalizing rows sum j with
  | nil =>
    cases ran
    simp [Port.corresponds]
  | cons part tail ih =>
    rw [VisitLines.issue,q_.invoke room] at ran
    cases hit : fits lim part <;> rw [hit] at ran
    · cases ran
      intro t ht
      cases List.mem_singleton.mp ht
      exact h.matches enough part false hit rows
    simp only [reply,value,VisitLines.Score.update,↓reduceIte,bind,Except.bind,pure,Except.pure] at ran
    obtain ⟨j',later,eq⟩ := Core.Result.bind_ok ran
    cases eq
    intro item member
    rcases List.mem_cons.mp member with now|next
    · cases now; exact h.matches enough part true hit rows
    · exact ih later _ next

end

variable {c : Config} {l : Linked text u sym s t} (h : Weigh c l.toPort) (enough : Ready u n)
include h enough
theorem Weigh.scan (q_ : VisitLines.Score.Handler c p q) (backed : Reads heap d view (VisitLines.contents mem view))
    (limit : UInt64) (policy : Core.RunPolicy) :
    invoke text u s.worker (machine u n) heap (fields c limit c.first) d old =
      some (observe state old (VisitLines.Score.initial c limit mem view)) := by
  have src := q_.scanned (policy := policy) (m := mem) (data := view) (lim := limit) (Nat.le_refl _)
  rw [←captures]
  exact l.walk backed src (h.corresponds enough q_ (Nat.le_refl _) _ src) old

end Vive.C.Callback.Lines
