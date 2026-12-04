-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Symbolic.Scalars
import Vive.Core.Native.ObjectC.Managed.Symbolic.Records
import Vive.Core.Native.ObjectC.Managed.Symbolic.Collections
import Vive.Core.Native.ObjectC.Managed.Symbolic.Items
import Vive.Core.Native.ObjectC.Managed.Symbolic.Frames
import Vive.Core.Native.ObjectC.Managed.Run
import Vive.C.Objects.Managed.Symbolic.Simulation

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

open C.Objects.Managed (Action ask)
open C.Objects.Managed.Symbolic (Through Agrees)

def effect? (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) (op : Op) :=
  scalar? cut cfg s m op <|> records? cut cfg s m op <|> collection? cut cfg s m op <|> items? cut cfg s m op

def resume (cut : Nat) (p : Checked) (f : Frame) (ks : List Caller) (m : Memory) (op : Op)
    (yes no : Nat) (cfg : RunPolicy) : Option State :=
  match op with
  | .call name _ args [] => call p f ks m name args yes no
  | op => do
    let effect ← effect? cut cfg f.values m op
    return .current {f with pc:=if effect.ok then yes else no,values:=effect.after} ks effect.memory

theorem resumes (band : Above k e) (site : f.proc.code[f.pc]? = some (.step op y n)) :
    Through (make e) (resume k p f ks m op y n cfg)
      (Machine.advance p cfg (frame e f) (ks.map (caller e)) m).toOption := by
  intro out h
  unfold resume at h
  split at h
  · rw [called site h]
    rfl
  · obtain ⟨eff,_,ok⟩ := Option.bind_eq_some.mp h
    cases ok
    have hit : runOp cfg (slots e f.values) m _ = .ok ⟨eff.ok,slots e eff.after,eff.memory⟩ := eff.exact_ e band
    rw [frame,Library.advance_step site hit]
    rfl

def action (cut : Nat) (p : Checked) (f : Frame) (ks : List Caller) (m : Memory) : Action State :=
  match f.proc.code[f.pc]? with
  | some (.jump pc) => .next (some (jump f ks m pc))
  | some (.ret ok) => .next (some (ret f ks m ok))
  | some (.step op y n) =>
    let reply := resume cut p f ks m op y n
    match Source.reservation op with
    | some (sparse,arg) =>
      match fixed f.values arg with
      | none => .next none
      | some size =>
        let d := Source.demand m sparse size.val
        ask d (reply ∘ Source.choose d)
    | none => .next (if Source.independent op then reply {} else none)
  | _ => .next none

theorem agrees (band : Above k e) :
    Agrees (make e) (action k p f ks m) (Source.action p (frame e f) (ks.map (caller e)) m) := by
  cases h : f.proc.code[f.pc]? with
  | none => rw [action,h]; exact .missed
  | some ins =>
    have site : (frame e f).proc.code[(frame e f).pc]? = some ins := h
    cases ins with
    | fault => rw [action,h]; exact .missed
    | jump dst =>
      simp only [action,h,Source.action,site,jumped h]
      apply Agrees.next
      apply Through.returns
      rfl
    | ret ok =>
      simp only [action,h,Source.action,site,returned h]
      apply Agrees.next
      apply Through.returns
      rfl
    | step op y n =>
      simp only [action,h,Source.at_step site]
      cases Source.reservation op with
      | none =>
        simp only
        split
        · exact .next (resumes band h)
        · exact .missed
      | some pair =>
        rcases pair with ⟨sparse,arg⟩
        simp only
        cases fixed f.values arg with
        | none => exact .missed
        | some size =>
          have value : readArg (frame e f).slots arg = .ok size.val := size.property e
          simp only [Source.requested,value]
          exact Agrees.ask fun _ => resumes band h

def step (k : Nat) (p : Checked) : State → Action State
  | .current f ks m => action k p f ks m
  | .done _ => .next none

theorem aligned (band : Above k e) (s : State) : Agrees (make e) (step k p s) (Source.step p (make e s)) := by
  cases s
  · exact agrees band
  · exact .missed

end Vive.Core.Native.ObjectC.Managed.Symbolic
