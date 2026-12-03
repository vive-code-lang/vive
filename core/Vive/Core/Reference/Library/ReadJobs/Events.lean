-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ReadJobs.Observations

/-! Decode each verified worker request and expose the actual branch
    taken by its callback. A successful start or join requires the
    relevant words to be present in the reported reply. -/
namespace Vive.Core.Reference.Library.ReadJobs

open Dialogue

abbrev scalar (e : Env) (level i : Nat) := (parameters e).scalar (level,i)
abbrev handle (e : Env) := scalar e 0 1
abbrev answer (e : Env) : Read := ⟨scalar e 0 1,scalar e 0 2⟩

private theorem decoded {e : Env} {slots : Slots} (h : ∃ w, slots[i]! = some (.word w)) :
    word? slots i = some (scalar (e.bind slots m) 0 i) := by
  obtain ⟨w,atSlot⟩ := h
  have val := answer_word (e := e) (m := m) atSlot
  have eq : scalar (e.bind slots m) 0 i = w := Value.word.inj (Option.some.inj val)
  simp [word?,atSlot,eq]

def Began (b : Bool) (next : Env) : Option UInt64 := if b then some (handle next) else none
def Joined (b : Bool) (next : Env) : Option Read := if b then some (answer next) else none

def Turn (p : Checked) (oracle : Provider.Oracle σ) (e : Env) (emit : Bool → Env → Event)
    (yes no : Script) (xs : List Exchange) (stop : Machine.Stop) (mem : Memory) (final : σ) : Prop :=
  ∃ b slots m state tail, let next := e.bind slots m
    observed xs = (observed tail).map (emit b next :: ·) ∧
      Trace p oracle (if b then yes else no) next state tail stop mem final

variable {e : Env} {r : Replies}

private theorem turn (path : Trace p oracle (.call name args r yes no) e host xs stop mem final)
    (render : ∀ b slots m, (r.on b).holds (e.slots args) slots →
      observe ⟨name,e.slots args,b,slots⟩ = some (emit b (e.bind slots m))) :
    Turn p oracle e emit yes no xs stop mem final := by
  have cons {h t v} (known : observe h = some v) :
      observed (h::t) = (observed t).map (v :: ·) := by
    simp [observed,List.mapM_cons,known]
    cases List.mapM observe t <;> rfl
  cases path with
  | call _ valid more => exact ⟨_,_,_,_,_,cons (render _ _ _ valid),more⟩

theorem began (path : Trace p oracle (start (wordAt l i) yes no) e host xs stop mem final) :
    Turn p oracle e (fun b next => .start (scalar e l i) (Began b next)) yes no xs stop mem final := by
  apply turn path
  intro b slots m h
  have id : word? (e.slots #[wordAt l i,.vacant]) 0 = some (scalar e l i) := by
    unfold word? Env.slots
    rw [Adapter.Env.read]; rfl
  cases b
  · simp [observe,id,Began]
  · have got := decoded (e := e) (m := m) (i := 1) (h 1 (by decide))
    simp [observe,id,got,Began]

theorem cancelled (path : Trace p oracle (cancel (wordAt l i) yes no) e host xs stop mem final) :
    Turn p oracle e (fun b _ => .cancel (scalar e l i) b) yes no xs stop mem final := by
  apply turn path
  intro b slots m _
  have id : word? (e.slots #[wordAt l i]) 0 = some (scalar e l i) := by
    unfold word? Env.slots
    rw [Adapter.Env.read]; rfl
  simp [observe,id]

theorem joined (path : Trace p oracle (join (wordAt l i) yes no) e host xs stop mem final) :
    Turn p oracle e (fun b next => .join (scalar e l i) (Joined b next)) yes no xs stop mem final := by
  apply turn path
  intro b slots m h
  have id : word? (e.slots #[wordAt l i,.vacant,.vacant]) 0 = some (scalar e l i) := by
    unfold word? Env.slots
    rw [Adapter.Env.read]; rfl
  cases b
  · simp [observe,id,Joined]
  · have first := decoded (e := e) (m := m) (i := 1) (h 1 (by decide))
    have second := decoded (e := e) (m := m) (i := 2) (h 2 (by decide))
    simp [observe,id,read?,first,second,Joined]

theorem ended (path : Trace p oracle (.done b values) e host xs stop mem final) :
    observed xs = some [] ∧ stop = .returned b (e.slots values) := by
  cases path; exact ⟨rfl,rfl⟩

end Vive.Core.Reference.Library.ReadJobs
