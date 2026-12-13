-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Writes
import ViveProofs.Concurrency.Interference.Sites
import Vive.Core.Reference.Interleaving.Objects

/-! Readers can inspect shared bytes, host text or packed objects.
    If both active instructions preserve memory, rerunning either
    across the other sees the same backing and result. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference Interleaving
open Confluence (Thread Job job)

def frameOnly (ins : Instr) := Confluence.instruction ins && !(ins matches .step (.byteStore ..) ..)

def readOp : Op → Bool
  | .byteLoad .. | .equalViews .. | .host .. => true
  | .object o => !(o matches .write .. | .lend .. | .restore ..)
  | _ => false

private def observed : Instr → Bool
  | .step op .. => readOp op
  | _ => false

def readOnly (ins : Instr) := frameOnly ins || observed ins

/-- Parent disposal can change the owner logs and held capacity. It keeps
    the byte regions intact. Simultaneous arms still use their own checks. -/
def bounded (i : Instr) := Confluence.instruction i || match i with
  | .step (.drop _) .. => true
  | _ => readOnly i

theorem bounded.cases (ok : bounded i) :
    (Confluence.instruction i || readOnly i) ∨ ∃ slot y n, i = .step (.drop slot) y n := by
  unfold bounded at ok
  split at ok
  · exact .inr ⟨_,_,_,rfl⟩
  · exact .inl ok

theorem localWrites {a : Thread} (pure_ : accepts a (fun _ => frameOnly)) : a.eligible ∧ a.write = none := by
  cases hit : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,hit,Option.any] at pure_
  · contradiction
  rename_i ins
  obtain ⟨local_,n⟩ := Bool.and_eq_true_iff.mp pure_
  refine ⟨by simpa [Thread.eligible,hit] using local_,?_⟩
  simp only [Thread.write,hit,bind,Option.bind]
  cases ins <;> try rfl
  case step op _ _ => cases op <;> first | contradiction | rfl

theorem Commute.only (pure_ : accepts a (fun _ => frameOnly)) : Commute (advance p cfg policy) a b m :=
  Commute.frame (localWrites pure_).1 (localWrites pure_).2

private theorem possible (read : readOp op) : basic d (.step op y n) := by cases op <;> first | contradiction | rfl

theorem readOnly.supported (ok : readOnly i) : allowed d i := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact Interference.supported (Bool.and_eq_true_iff.mp h).1
  · cases i <;> try contradiction
    case step op _ _ => cases op <;> first | contradiction | rfl

theorem bounded.supported (ok : bounded i) : allowed d i := by
  rcases bounded.cases ok with h | ⟨_,_,_,rfl⟩
  · exact (Bool.or_eq_true_iff.mp h).elim Interference.supported readOnly.supported
  · rfl

private theorem read (ok : readOp op) (raw : runOp policy s m op = .ok out) : out.mem = m := by
  cases op <;> try contradiction
  case object op =>
    exact Objects.observed raw (by cases op <;> first | contradiction | rfl)
      (by cases op <;> first | contradiction | rfl) (by rintro _ _ _ _ rfl; contradiction)
  all_goals
    suffices h : Result.Ensures (fun e : Effect => e.mem = m) _ by unfold Result.Ensures at h; exact h _ raw
    simp only [runOp,hostOp]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | rfl
      | split

private theorem readMem (ok : readOp op) (pc : f.proc.code[f.pc]? = some (.step op y n))
    (step : Machine.advance p policy f stack m = .ok out) : Confluence.memory out = m := by
  cases InstructionStep.observed step with
  | op site raw =>
    cases Option.some.inj (pc.symm.trans site)
    exact read ok raw
  | jump | refused | call => rfl
  | ret => cases stack <;> rfl
  | fault site => cases pc.symm.trans site

theorem same (ok : accepts a (fun _ => readOnly)) (ran : advance p cfg policy a m = .ok (u,z)) : z = m := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,pc,Option.any] at ok
  · contradiction
  rename_i ins
  rcases Bool.or_eq_true_iff.mp ok with yes | reader
  · obtain ⟨eligible,none_⟩ := localWrites (a := a) (by simpa [accepts,pc] using yes)
    rw [vary eligible ran,none_]; rfl
  · cases ins <;> try contradiction
    rw [ordinary pc (possible reader)] at ran
    cases step : Machine.advance p policy a.frame a.stack m <;> simp only [step,Except.map] at ran
    · contradiction
    cases ran
    exact readMem reader pc step

theorem Commute.reads (left : accepts a (fun _ => readOnly)) (right : accepts b (fun _ => readOnly)) :
    Commute (advance p cfg policy) a b m := by
  intro _ _ _ _ x y
  have le := same left x
  have re := same right y
  subst_vars
  exact ⟨_,y,x⟩

theorem reading {scope : Hosted.Certificate src p name} (profile : inventory p (fun _ => readOnly))
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (ready : Runnable.Progress p cfg policy scope.proc args m Hosted.closed () (fun _ _ => true)) :
    Connection (Source.entry p cfg policy scope.proc args m) := by
  refine ⟨ready,?_⟩
  rintro _ ⟨_,_,_,ran,rfl⟩
  obtain ⟨clean,active⟩ := known (visits (scope := scope) typed ran)
  refine ⟨clean,?_,?_⟩
  · exact fun a h => Confluence.accepts.mono ((active a h).accepts profile) (fun _ _ => readOnly.supported)
  · apply pairs
    exact fun one two _ => Commute.reads ((active _ (present one)).accepts profile) ((active _ (present two)).accepts profile)

end ViveProofs.Concurrency.Interference
