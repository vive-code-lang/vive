-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Rows
import Vive.C.Views.Worker.Passage

/-! A successful group follows one complete scalar cycle per byte.
    The final slot values equal one publication of the last sampled
    value and the advanced cursor. Every replayed step is internal. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views C.Views.Lanes
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len : UInt64} {a : Descriptor} {heap : Heap}

open C.Views.Program (Passage ClosedAt advance)
variable {get : C.Views.Program.Resolver}
variable {k : Shape w p} {x : UInt8}

private theorem closed (action : C.Views.Lanes.Action p select state b next lbl) (hit : w.fetch l = some b) : ClosedAt get w l := by
  intro call_ eq
  rw [hit] at eq
  cases action <;> cases eq

private theorem advanced (action : C.Views.Lanes.Action p select state b next lbl) (hit : w.fetch l = some b)
    (eval : b.eval w.vars data heap = some (.running f)) :
    advance get w ⟨l,data,heap⟩ ks = .go w f ks := by
  cases action <;> simp [advance,hit,C.Views.Program.ordinary,C.Views.step,eval]

abbrev Tour (get : Program.Resolver) (w : Worker) (ks : List Program.Saved) (heap : Heap) (p : Plan) (n : Nat) (s t : Slots) :=
  Passage get Packed.portable n (.go w ⟨p.fallback,s,heap⟩ ks) (.go w ⟨p.fallback,t,heap⟩ ks)

theorem path {k : Layout w p} {finish : String × Phase} (h : At k s a i end_) (span : i < end_) (fit : i < a.len) (read : a.load? heap i = some x)
    (ok : Chosen k s i x select) (chain : C.Views.Lanes.Path w p select finish loc status n) :
    Passage get Packed.portable n (.go w ⟨loc,frame k s i x status,heap⟩ ks)
      (.go w ⟨finish.1,frame k s i x finish.2,heap⟩ ks) := by
  induction chain with
  | done => exact .done
  | more hit op _ ih =>
    apply Passage.step (closed op hit)
    rw [advanced op hit (move h span fit read ok op)]
    exact ih

theorem opens (rows : C.Views.Lanes.Path w p select (dst,.advanced) l .enter n) :
    advance get w ⟨l,s,heap⟩ ks = Program.ordinary get w ⟨l,s,heap⟩ ks := by
  cases rows with
  | more hit op _ => rw [advance,hit]; cases op <;> rfl

theorem positive (k : Shape w p) : 0 < cost w p := by
  have proof := k.steps
  generalize cost w p = n at proof ⊢
  cases proof; omega

theorem group (h : At k.toLayout s a i end_) (positive : 0 < n) (fit : Space i end_ a.len n)
    (samples_ : samples a heap i n = some xs) (ok : ∀ b ∈ xs, p.trial b = some true) :
    ∃ b, xs.getLast? = some b ∧ Tour get w ks heap p (n*cost w p) s (publish k.toLayout s b (fold p.method xs) (cursor i n)) := by
  induction n generalizing xs i s with
  | zero => omega
  | succ n ih =>
    rw [samples] at samples_
    obtain ⟨b,got,more⟩ := Option.bind_eq_some.mp samples_
    obtain ⟨ys,read,eq⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj eq
    have first : Tour get w ks heap p (cost w p) s (publish k.toLayout s b b.toUInt64 (i+1)) :=
      path h (bound fit positive).1 (bound fit positive).2 got (chosen h (ok b (.head _))) k.steps
    by_cases zero : n = 0
    · subst n
      cases Option.some.inj read
      exact ⟨b,rfl,by simpa [cursor,fold] using first⟩
    · have span : Space (i+1) end_ a.len n := tail fit (k:=1) (by omega)
      obtain ⟨v,last,pass⟩ := ih (h.published b b.toUInt64 (i+1)) (by omega) span read (fun b hb => ok b (.tail _ hb))
      have total := first.then_ pass
      have e : cursor (i+1) n = cursor i (n+1) := by rw [Nat.add_comm n 1,cursor_add]; rfl
      rw [h.overwrite,e] at total
      exact ⟨v,by rw [List.getLast?_cons,last]; rfl,by simpa [fold,Nat.succ_mul] using total⟩
end ViveProofs.Renderer.Views.Lanes
