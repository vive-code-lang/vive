-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Guarded
import Vive.Core.Reference.Interleaving.Closed

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Task World)
open FrameOccupancy

theorem Event.shielded {p : Checked} {k : Watch p.records} (step : Event driver p cfg policy t w host u v next)
    (safe : Control p names) (grants : permissions p names)
    (live : Visits source p names policy q args t) (held : Shield k post t) (backed : valid w.memory k.view) :
    Shield k post u ∧ k.guards w.memory v.memory := by
  induction step generalizing q args post with
  | ordinary _ action => exact action.shielded grants live held backed
  | wait => exact ⟨held,Watch.refl backed⟩
  | call answer =>
    cases live with | active here =>
      cases held with | active before =>
        have registered := here.site.known
        obtain ⟨kept,stable⟩ := Watch.provider answer safe grants registered before.current backed
        exact ⟨.active (before.next stable),kept⟩
  | left _ ih =>
    cases live with | joining _ _ _ _ left _ =>
      cases held with | fork l r resume =>
        obtain ⟨next,stable⟩ := ih left l backed
        exact ⟨.fork next r resume,stable⟩
  | right _ ih =>
    cases live with | joining _ _ _ _ _ right =>
      cases held with | fork l r resume =>
        obtain ⟨next,stable⟩ := ih right r backed
        exact ⟨.fork l next resume,stable⟩

theorem Event.guards {p : Checked} {k : Watch p.records} (step : Event driver p cfg policy t w host u v next)
    (safe : Control p names) (grants : permissions p names)
    (live : Forest source p names policy q args t) (held : Shield k post t) (backed : valid w.memory k.view) :
    Shield k post u ∧ k.guards w.memory v.memory :=
  step.shielded safe grants (live.visits safe) held backed

theorem Forest.protects {p : Checked} {k : Watch p.records} {w : World} (live : Forest source p names policy q args t) (safe : Control p names)
    (grants : permissions p names) (answers : Respondent p names driver)
    (holds : Shield k post t) (initial : valid w.memory k.view)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (next,v,after)) :
    Shield k post next ∧ k.guards w.memory v.memory := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨holds,Watch.refl initial⟩
  | cons tick tail ih =>
    obtain ⟨⟨_,_,_⟩,one,rest⟩ := Result.bind_ok ran
    obtain ⟨next,event⟩ := live.step safe answers one
    obtain ⟨held,before⟩ := event.guards safe grants live holds initial
    obtain ⟨final,after⟩ := ih next held before.1 rest
    exact ⟨final,Watch.trans before after⟩

/-- Every initially backed region remains backed. Its only possible
    edits are through mutable views of that same region at entry.
    Newly allocated temporary byte regions may appear and disappear. -/
def Protected (rs : List Record) (q : CheckedProc) (args : Slots) (m n : Memory) :=
  ∀ v, valid m v → valid n v ∧ ∀ pos, ¬offers rs q args v.region pos →
    n.regions[v.region]!.data[pos]? = m.regions[v.region]!.data[pos]?

theorem protectedBytes {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (grants : permissions p c.frame.names) (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Protected p.records c.proc args w.memory v.memory := by
  have input : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  intro original valid
  let k : Watch p.records := ⟨original,offers p.records c.proc args original.region⟩
  have first := startShield (k := k) typed.arity (has_rights grants input.registered) (fun _ h => h)
  exact (Forest.protects (.active input ⟨_,.root,.entry⟩) c.control grants answers (.active first) valid ran).2

def Separate (rs : List Record) (q : CheckedProc) (args : Slots) :=
  ∀ (i j : Nat) u v, i ≠ j → editable q.decl i →
    args[i]! = some (.byteView u) → args[j]! = some (.byteView v) → ∀ r pos,
    covers (Objects.scale u (width rs q.decl i)) r pos → ¬covers (Objects.scale v (width rs q.decl j)) r pos

theorem Protected.readOnly (safe : Protected rs q args m n) (apart : Separate rs q args)
    (atSlot : args[j]! = some (.byteView v)) (ro : editable q.decl j = false)
    (present : valid m (Objects.scale v (width rs q.decl j)))
    (inside : covers (Objects.scale v (width rs q.decl j)) r i) :
    n.regions[r]!.data[i]? = m.regions[r]!.data[i]? := by
  cases inside.1
  apply (safe _ present).2
  rintro ⟨t,b,edit,read,here⟩
  have ne : t ≠ j := by rintro rfl; rw [ro] at edit; contradiction
  exact apart _ _ b v ne edit read atSlot _ _ here inside

theorem stockBytes {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (grants : permissions p c.frame.names)
    (ran : Schedule.run p cfg policy (Execution.start c.proc args banks) w ticks = .ok (t,v)) :
    Protected p.records c.proc args w.memory v.memory := by
  have noReply : Respondent p c.frame.names closed := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  exact protectedBytes typed grants noReply (ordinarySchedule (host := ()) ran)

end Vive.Core.Reference.Interleaving.Hosted
