-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Reply

/-!
# Observations at a read-only reduction boundary

The argument prefix is the part of the return frame visible to
the caller. The label test selects its actual continuation and
successful publication yields the expected prefix. Each numerical
call advances the provider state and resumes at the actual label.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
open Provider (Oracle Execution)
open Machine (Stop)
variable {d : Plan} {p : Checked} {q : CheckedProc} {pt : Point d} {s : Slots} {m : Memory}
variable {policy : RunPolicy} {oracle : Oracle σ} {host : IEEE.Ambient.Formula.Host σ}

def visible (n : Nat) : Stop → Stop
  | .returned ok cells => .returned ok (cells.extract 0 n)
  | .fault why => .fault why

def Sees (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (q : CheckedProc) (pc : Nat) (s : Slots)
    (m : Memory) (st : σ) (result : Stop) (endMem : Memory) (last : σ) :=
  ∃ full, At p policy oracle q pc s m st full endMem last ∧ visible q.decl.args.length full = result

theorem same (eq : Same p policy oracle q m pc s pc' s') :
    Sees p policy oracle q pc s m st res mem last ↔ Sees p policy oracle q pc' s' m st res mem last := by
  unfold Same at eq
  unfold Sees
  simp only [eq]

variable (code : Cycle d p q) (h : State pt q s d.invariant)

include h in
private theorem compared :
    Machine.advance p policy ⟨q,code.head,s⟩ [] pt.x.mem =
      .ok (.next ⟨q,if pt.i < pt.x.words d.limit then code.yes else code.done,s⟩ [] pt.x.mem) := by
  have lhs := h.known (d.counter,Atom.index) (.head _)
  have rhs := h.known (d.limit,.word d.limit) (.tail _ (.tail _ (.tail _ code.parameter)))
  simp only [Atom.eval] at lhs rhs
  simp [Machine.advance,code.condition,Plan.test,runOp,word lhs,word rhs,Vive.Core.IR.Cmp.eval,bind,Except.bind,pure,Except.pure]

include h in
theorem branch :
    Sees p policy oracle q code.head s pt.x.mem st res mem last ↔
      Sees p policy oracle q (if pt.i < pt.x.words d.limit then code.yes else code.done) s pt.x.mem st res mem last :=
  same (fun _ _ _ _ => Execution.after (compared code h))

include h in
theorem finish (code : Code d p q) :
    Sees p policy oracle q code.done s pt.x.mem st res mem last ↔
      res = .returned true (published d pt.x pt.value) ∧ mem = pt.x.mem ∧ last = st := by
  obtain ⟨t,end_,next⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.write (by simp [Safe,Rule.ready]) h
  have ret : Machine.advance p policy ⟨q,code.ret,t⟩ [] pt.x.mem = .ok (.stop (.returned true t) pt.x.mem) := by
    simp [Machine.advance,code.finish,pure,Except.pure]
  rw [same next]
  unfold Sees At
  simp only [Execution.after ret,Provider.After,visible,← arity code.aligned]
  constructor
  · rintro ⟨_,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨congrArg (Stop.returned true) (exposed end_.known),rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,⟨rfl,rfl,rfl⟩,congrArg (Stop.returned true) (exposed end_.known)⟩

theorem called (code : ServiceCall d p q) (host_ : Provides code oracle host) (safe : Bounded pt) (req : State pt q s d.request) :
    Sees p policy oracle q code.call s pt.x.mem st res mem last ↔
      ∃ v mid, request pt host st v mid ∧ Sees p policy oracle q code.cont (update (d := d) s v) pt.x.mem mid res mem last := by
  unfold Sees
  simp only [invoked code host_ safe req.known]
  constructor
  · rintro ⟨stop,⟨v,mid,have_,later⟩,seen⟩
    exact ⟨v,mid,have_,stop,later,seen⟩
  · rintro ⟨v,mid,have_,stop,later,seen⟩
    exact ⟨stop,⟨v,mid,have_,later⟩,seen⟩

end ViveProofs.Arithmetic.Ambient.Region
