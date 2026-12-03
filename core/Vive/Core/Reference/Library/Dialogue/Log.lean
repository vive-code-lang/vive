-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Visible
import Vive.Core.Reference.Provider.Log

/-! When every selected request is a native symbol, the script's
    transcript is the chronological list of actual external calls in
    the provider interpreter, including their inputs and reply frames. -/
namespace Vive.Core.Reference.Library.Dialogue

open Provider (Oracle recording)

def emitted : Provider.Observer σ Exchange
  | .external sym, args, _, _, out, _ => [⟨.external sym,args,out.ok,out.slots⟩]
  | _,_,_,_,_,_ => []

def Target.native : Target → Prop
  | .external _ => True
  | .procedure _ => False

def Script.native : Script → Prop
  | .done .. => True
  | .call port _ _ y n => port.native ∧ y.native ∧ n.native

private theorem Script.branch {name : Target} {yes no : Script}
    (h : (Script.call name args r yes no).native) (b : Bool) : (if b then yes else no).native := by
  cases b
  · exact h.2.2
  · exact h.2.1

theorem Invoked.forgetLog (h : Invoked p (recording oracle events) e before port args result m next) :
    Invoked p oracle e before.1 port args result m next.1 := by
  cases port with
  | procedure => obtain ⟨_,name,run⟩ := h; exact ⟨_,name,run.forgetLog⟩
  | external => obtain ⟨_,issued,tag,eq⟩ := h; exact ⟨_,issued.1,tag,eq⟩

theorem Supplied.logging (h : Supplied p oracle script e before.1) :
    Supplied p (recording oracle events) script e before := by
  induction script generalizing e before with
  | done => trivial
  | call _ _ _ _ _ iy ino =>
    intro stop mem next call
    obtain ⟨b,slots,tag,valid,more⟩ := h _ _ _ call.forgetLog
    refine ⟨b,slots,tag,valid,?_⟩
    cases b
    · exact ino more
    · exact iy more

theorem Trace.forgetLog (t : Trace p (recording oracle events) script e before xs result m last) :
    Trace p oracle script e before.1 xs result m last.1 := by
  induction t with
  | done => exact .done
  | call used valid _ ih => exact .call used.forgetLog valid ih

private theorem Invoked.emitted {port : Target} (ext : port.native)
    (ran : Invoked p (recording oracle Dialogue.emitted) e before port args (.returned b slots) m next) :
    next.2 = before.2 ++ [⟨port,e.slots args,b,slots⟩] := by
  cases port
  · contradiction
  obtain ⟨out,used,tag,_⟩ := ran
  cases tag
  exact used.2

private theorem Invoked.withLog {port : Target} (ext : port.native)
    (ran : Invoked p oracle e host port args (.returned b slots) m next) :
    Invoked p (recording oracle Dialogue.emitted) e (host,xs) port args (.returned b slots) m
      (next,xs ++ [⟨port,e.slots args,b,slots⟩]) := by
  cases port
  · contradiction
  obtain ⟨out,used,tag,last⟩ := ran
  cases tag
  exact ⟨out,⟨used,rfl⟩,rfl,last⟩

theorem Trace.emitted {script : Script}
    (t : Trace p (recording oracle Dialogue.emitted) script e host xs result m last) (ext : script.native) :
    last.2 = host.2 ++ xs := by
  induction t with
  | done => simp
  | call used _ remain ih =>
    rw [ih (Script.branch ext _),Invoked.emitted ext.1 used]
    simp

theorem Trace.withLog {script : Script} (t : Trace p oracle script e host xs result m last)
    (ext : script.native) (init : List Exchange) :
    Trace p (recording oracle Dialogue.emitted) script e (host,init) xs result m (last,init++xs) := by
  induction t generalizing init with
  | done => simp only [List.append_nil]; exact .done
  | call used valid _ ih =>
    have issue := Invoked.withLog (xs := init) ext.1 used
    have logged := Trace.call issue valid (ih (Script.branch ext _) _)
    simpa only [List.append_assoc,List.singleton_append] using logged

/-- All and only the external histories of the selected program, with
    the same public results, host state and final memory. -/
theorem Implements.logged_iff {script : Script} (cert : Implements p q inputs script)
    (all : script.native) (given : Supplied p oracle script e host) :
    Returned p (recording oracle emitted) q inputs e (host,[]) result mem (last,xs) ↔
      Trace p oracle script e host xs result mem last := by
  rw [cert (given.logging (before := (host,[])))]
  constructor
  · rintro ⟨trace,h⟩
    have same : xs = trace := h.emitted all
    subst xs
    exact h.forgetLog
  · intro h; exact ⟨xs,h.withLog all []⟩

end Vive.Core.Reference.Library.Dialogue
