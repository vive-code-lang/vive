-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Moves

/-! A progress measure for real instruction scheduling. Its first component counts outstanding handshake interactions. The second counts pure instructions before the next required interaction. After the last event it counts the remaining instructions in both workers. A step that neither decreases the measure nor changes its focus must have received the opposite priority. -/
namespace Vive.C.Sync.Source

open Joined (Phase Side)
open Native (Recipe)
variable {p : Core.Checked} {tm t : Timer p}

def focus (at_ : Phase) := at_.required.head?.getD Side.right
def rank (at_ : Phase) := at_.required.length

private theorem required (at_ : Phase) (v : at_ ≠ .done) :
    (Recipe.forecast cfg seed at_ (focus at_)).isNone = false := by cases at_ <;> first | contradiction | rfl

private theorem responds (at_ : Phase) (op : Recipe.forecast cfg seed at_ s = some (r,next_)) :
    rank next_ < rank at_ ∨ (next_ = at_ ∧ s ≠ focus at_ ∧ at_ ≠ .done) := by
  cases at_ <;> cases s <;> cases op <;> decide

def Timer.work (t : Timer p) :=
  if t.phase = .done then t.wait_ .left + t.wait_ .right else t.wait_ (focus t.phase)

def Timer.measure (t : Timer p) := (rank t.phase,t.work)
def Decreased (before after_ : Timer p) :=
  Prod.Lex (· < ·) (· < ·) after_.measure before.measure

theorem Closed.focused (s : Closed cfg seed last nodes) (mem : t.node ∈ nodes) (more : t.phase ≠ .done) :
    t.choose (focus t.phase) = focus t.phase :=
  t.chose (by simp [Timer.stopped,s.stopped mem,required t.phase more])

private theorem locally (count : t.wait_ side = k+1) :
    Decreased t (t.set side k) ∨
      ((t.set side k).work = t.work ∧ side ≠ focus t.phase ∧ t.phase ≠ .done) := by
  by_cases done_ : t.phase = .done
  · left
    apply Prod.Lex.right
    change (t.set side k).work < t.work
    have phase : (t.set side k).phase = .done := done_
    simp only [Timer.work,phase,done_,↓reduceIte]
    cases side <;> simp [Timer.set,count]
  · by_cases turns : side = focus t.phase
    · left
      apply Prod.Lex.right
      change (t.set side k).work < t.work
      have phase : (t.set side k).phase = t.phase := rfl
      simp [Timer.work,phase,done_,←turns,count]
    · right
      refine ⟨?_,turns,done_⟩
      have phase : (t.set side k).phase = t.phase := rfl
      simp only [Timer.work,phase,done_,↓reduceIte,Timer.other _ (Ne.symm turns)]

private theorem advancement (step_ : Action cfg seed t side tm rs) :
    Decreased t tm ∨ (tm.phase = t.phase ∧ tm.work = t.work ∧ side ≠ focus t.phase ∧ t.phase ≠ .done) := by
  cases step_ with
  | local_ count =>
    exact (locally count).imp_right (fun stays => ⟨rfl,stays⟩)
  | @event r next_ z timer pred _ =>
    rcases responds _ pred with down | ⟨rfl,side_,active⟩
    · exact .inl (Prod.Lex.left _ _ down)
    · right
      refine ⟨rfl,?_,side_,active⟩
      have phase : (t.post side t.phase z.next.head z.next.length).phase = t.phase := rfl
      simp only [Timer.work,phase,active,↓reduceIte]
      exact Timer.other _ (Ne.symm side_)

theorem Action.progress (step_ : Action cfg seed t (t.choose s) tm rs) (graph : Closed cfg seed last nodes) (mem : t.node ∈ nodes) :
    Decreased t tm ∨ (tm.phase = t.phase ∧ tm.measure = t.measure ∧ s ≠ focus t.phase) := by
  rcases advancement step_ with down | ⟨phase,wait_,peer,active⟩
  · exact .inl down
  · exact .inr ⟨phase,by simp [Timer.measure,phase,wait_],fun eq => peer (by rw [eq,graph.focused mem active])⟩

end Vive.C.Sync.Source
