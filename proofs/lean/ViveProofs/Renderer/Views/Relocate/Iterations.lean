-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Cycle

/-! A prefix of complete transfers in the ordinary cycle. Each
    iteration takes seven label transitions. A complete copy
    reaches its exit after one more test. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {s : C.Views.Slots} {j : Job} {m : Heap}
variable (a : Inputs c j s)
include a

theorem iterations (room : Room j) (k : Nat) (le : k ≤ j.laps.toNat) (ran : j.history m k = some o) :
    Steps c s (7*k) .test (frame j 0 (previous c s)) m .test (cursor c s j k o) o.heap := by
  induction k generalizing o with
  | zero => cases Option.some.inj ran; exact .done
  | succ k ih =>
    obtain ⟨before,was,step_⟩ := Option.bind_eq_some.mp ran
    obtain ⟨x,read,tail⟩ := Option.bind_eq_some.mp step_
    obtain ⟨next,write,e⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj e
    have path := ih (by omega) was
    have turn := cycle a (last:=valueOf c s before) room (show k < j.laps.toNat by omega) read write
    rw [show 7*(k+1) = 7+7*k by omega]
    exact path.then_ turn

private theorem lastTest (t : Cells) (end_ : t.laps = 0) :
    ScalarTrace w 1 (point c s .test t m) (.running ⟨c.route.exit,board c s t,m⟩) := by
  let e := c.route.block p .test
  have v : Workers.WordVal (access c s t) (C.Views.Counted.constant 0) 0 := eval_literal (word_range 0)
  have test := condition ((asWord (a.lapsAt t)).equal (asWord v))
  unfold access at test
  have ran : e.eval w.vars (board c s t) m = some (.running ⟨c.route.exit,board c s t,m⟩) := by
    simp [e,Route.block,Block.eval,test,end_]
  exact ScalarTrace.one (c.row .test) rfl ran

theorem completed (room : Room j) (trace : j.history m j.laps.toNat = some state)
    (value : state.last = some x) :
    C.Views.Program.Passage find C.Views.Packed.portable (7*j.laps.toNat+1)
      (.go w ⟨p.fallback,s,m⟩ ks)
      (.go w ⟨c.route.exit,board c s (frame j j.laps.toNat (wordValue x.toUInt64)),state.heap⟩ ks) := by
  let post := frame j j.laps.toNat (wordValue x.toUInt64)
  have trail := iterations a room _ (Nat.le_refl _) trace
  have ready_ : cursor c s j j.laps.toNat state = post := by simp [cursor,valueOf,value,post]
  rw [ready_] at trail
  have ln : post.laps = 0 := by simp [post,frame]
  have seq := (trail.then_ (lastTest a post ln)).pass (find:=find) (ks:=ks)
  simpa only [Program.update,point,Route.label,a.initial,Nat.add_comm 1] using seq

end ViveProofs.Renderer.Views.Relocate
