-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Step
import ViveProofs.Renderer.Workers.Execution

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Machine (Bases Status)
open C.Objects.Group (walk)
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}
variable {r t : Machine.Next} {c : C.Objects.Group.Next}

/-- Resume an active source stack, or read its completed return. -/
def resume (p : Checked) (policy : RunPolicy) (fuel : Nat) : Machine.Next → Result (Machine.Stop × Memory)
  | .next f stack m => Machine.exec p policy fuel f stack m
  | .stop result m => .ok (result,m)

private theorem advance (step : Machine.advance p policy f stack m = .ok next) :
    resume p policy (n+1) (.next f stack m) = resume p policy n next := by
  simp only [resume,Machine.exec,step,bind,Except.bind]
  cases next <;> rfl

private theorem extend (steps : Workers.Prefix p policy n r t) (more : Nat) :
    resume p policy (n+more) r = resume p policy more t := by
  induction steps with
  | zero => simp
  | step one _ ih => rw [Nat.succ_add,advance one,ih]

def budget (n limit : Nat) : Machine.Next → Prop
  | .next .. => n = limit
  | .stop .. => n ≤ limit

/-- The two stacks after the same number of instructions. A
    completed invocation may have unused fuel. -/
def Snapshot (im : Image p root sym u) (notes : Core.Typing.Notes) (policy : RunPolicy) (base : Bases)
    (start : Machine.Next) (limit : Nat) (src : Machine.Next) (code : C.Objects.Group.Next) :=
  Together im notes policy base src code ∧
    ∃ n, budget n limit src ∧ Workers.Prefix p policy n start src

theorem Snapshot.suffix (sn : Snapshot im notes policy base r fuel t c) (more : Nat) :
    resume p policy (fuel+more) r = resume p policy more t := by
  obtain ⟨_,n,left,path⟩ := sn
  cases t with
  | next => rw [←left]; exact extend path more
  | stop =>
    have bound : n ≤ fuel := left
    have eq : fuel + more = n + (fuel + more - n) := by omega
    rw [eq,extend path]; rfl

theorem trace (typed : Core.Typing.WellTyped p root notes) (pair : Together im notes policy base r c) (fuel : Nat) :
    ∃ next, Snapshot im notes policy base r fuel next (walk (C.Objects.Machine.parse u) base fuel c) := by
  induction fuel generalizing r c with
  | zero => exact ⟨r,pair,0,by cases r <;> simp [budget],.zero⟩
  | succ k ih =>
    cases pair with
    | fault signed => exact ⟨_,.fault signed,0,Nat.zero_le _,.zero⟩
    | done vals st => exact ⟨_,.done vals st,0,Nat.zero_le _,.zero⟩
    | active state saved =>
      obtain ⟨_,go,both⟩ := progress typed state saved
      obtain ⟨next,keep,n,size,rest⟩ := ih both
      refine ⟨_,keep,n+1,?_,.step go rest⟩
      cases next <;> simp_all only [budget] <;> omega

def Agreement (im : Image p root sym u) (notes : Core.Typing.Notes) (policy : RunPolicy) (base : Bases)
    (start : Machine.Next) (limit : Nat) (v : Status) :=
  ∃ t code, Snapshot im notes policy base start limit t code ∧ code.visible = v

theorem Agreement.defined (a : Agreement im notes policy base r fuel v) : v ≠ .undefined := by
  obtain ⟨_,_,⟨h,_⟩,rfl⟩ := a
  cases h <;> intro eq <;> cases eq

theorem Agreement.returned (a : Agreement im notes policy base r fuel (.returned flag values bytes)) :
    ∃ s m, resume p policy fuel r = .ok (.returned flag s,m) ∧ bytes = m.regions ∧
      Typed.Parameters p.records im.proc.decl (im.proc.decl.liveOnExit flag) s ∧ ObjectC.Machine.Match im.scope base m s values := by
  obtain ⟨_,_,frame,visible⟩ := a
  have more := frame.suffix 0
  cases frame.1 with
  | active | fault => cases visible
  | done typed st => cases visible; exact ⟨_,_,more,rfl,typed,st⟩

theorem Agreement.done (a : Agreement im notes policy base r fuel v) (ok : resume p policy fuel r = .ok (.returned flag s,m)) :
    ∃ values, v = .returned flag values m.regions ∧
      Typed.Parameters p.records im.proc.decl (im.proc.decl.liveOnExit flag) s ∧ ObjectC.Machine.Match im.scope base m s values := by
  obtain ⟨_,_,frame,rfl⟩ := a
  have more := (frame.suffix 0).symm.trans ok
  cases frame.1 with
  | active | fault => cases more
  | done typed st => cases more; exact ⟨_,rfl,typed,st⟩

theorem Agreement.faulted (a : Agreement im notes policy base r fuel (.fault slots bytes)) :
    im.worker.signed ∧ ∃ why m, resume p policy fuel r = .ok (.fault why,m) ∧ bytes = m.regions := by
  obtain ⟨_,_,frame,visible⟩ := a
  have more := frame.suffix 0
  cases frame.1 with
  | active | done => cases visible
  | fault signed => cases visible; exact ⟨signed,_,_,more,rfl⟩

theorem Agreement.aborted (a : Agreement im notes policy base r fuel v) (ok : resume p policy fuel r = .ok (.fault why,m)) :
    im.worker.signed ∧ ∃ slots, v = .fault slots m.regions := by
  obtain ⟨_,_,frame,rfl⟩ := a
  have more := (frame.suffix 0).symm.trans ok
  cases frame.1 with
  | active | done => cases more
  | fault signed => cases more; exact ⟨signed,_,rfl⟩

theorem Agreement.location (a : Agreement im notes policy base r fuel (.running target)) :
    ∃ f ∈ im.all, ∃ pc s stack m, Workers.Prefix p policy fuel r (.next ⟨f.proc,pc,s⟩ stack m) ∧
      target.label = C.label pc ∧ target.heap = m.regions ∧ ObjectC.Machine.Match (im.context f) base m s target.slots ∧
      ObjectC.Partition.Located (im.context f) base m (ObjectC.Partition.phase f.aliases pc) s target.slots := by
  obtain ⟨_,_,⟨pair,_,size,path⟩,visible⟩ := a
  cases pair with
  | done | fault => cases visible
  | active state saved =>
    cases visible; cases size
    exact ⟨_,state.member,_,_,_,_,path,rfl,rfl,state.store,ObjectC.Partition.locations state.store state.fields⟩

end ViveProofs.Renderer.Objects.Group
