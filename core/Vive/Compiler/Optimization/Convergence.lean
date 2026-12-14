-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Borrows
import Vive.Compiler.Optimization.Segment

/-! A branch can disappear when both of its arms reach a common label.
Each arm may contain jumps, folded comparisons and assignments whose
destinations are private until overwritten. Follow the original machine
through the compressed region to justify the projected frame. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine FrameOccupancy.Composition

abbrev Sites := Nat → Point

/-- Facts at every instruction reached by a finite sequence inside
this activation with the same parked callers. -/
def Along (p : Checked) (policy : RunPolicy) (sites : Sites) (f : Frame) (ks : List Continuation) (m : Memory) :=
  ∀ {pc slots mem}, Segment p policy f ks m ⟨f.proc,pc,slots⟩ ks mem → Holds (sites pc) slots

theorem Along.here (path : Along p policy sites f ks m) : Holds (sites f.pc) f.slots := path .nil

theorem Along.after (known : Along p policy sites f ks m)
    (step : advance p policy f ks m = .ok (.next ⟨f.proc,pc,s⟩ ks n)) :
    Along p policy sites ⟨f.proc,pc,s⟩ ks n :=
  fun next => known (.cons step next)

namespace Convergence

inductive Trail (q : CheckedProc) (sites : Sites) (mask : Hidden) (finish : Nat) : Nat → Prop where
  | end_ : Trail q sites mask finish finish
  | skip (fetch : q.code[pc]? = some i) (pass : Local mask (fun _ => mask) (sites pc) i (.jump next))
      (tail : Trail q sites mask finish next) : Trail q sites mask finish pc

private theorem source (h : Together (fun _ => mask) lhs (.ok ⟨next,t,m⟩)) :
    ∃ s, lhs = .ok ⟨next,s,m⟩ ∧ Agree mask s t := by
  cases h
  exact ⟨_,rfl,by assumption⟩

theorem Trail.run (trail : Trail q sites mask dst pc) (known : Along p policy sites ⟨q,pc,s⟩ ks m)
    (eq : Agree mask s t) : ∃ u, Segment p policy ⟨q,pc,s⟩ ks m ⟨q,dst,u⟩ ks m ∧ Agree mask u t := by
  induction trail generalizing s with
  | end_ => exact ⟨s,.nil,eq⟩
  | @skip pc i next fetch pass _ ih =>
    obtain ⟨s',ran,eq'⟩ := source (pass.step (mem := m) (policy := policy) known.here eq)
    have step : advance p policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,next,s'⟩ ks m) := by
      rw [performed (f := ⟨q,pc,s⟩) fetch pass.left,ran]
      rfl
    obtain ⟨u,path,match_⟩ := ih (known.after step) eq'
    exact ⟨u,.cons step path,match_⟩

structure Fork (q : CheckedProc) (sites : Sites) (mask final : Hidden) (pc : Nat) (a b : Arg) (y n dst : Nat) : Prop where
  reads : WordOperand (sites pc).shape.get a ∧ WordOperand (sites pc).shape.get b
  wide : mask.covered final
  yes : Trail q sites final dst y
  no : Trail q sites final dst n

theorem Fork.run (fork : Fork q sites mask final pc a b y n dst) (fetch : q.code[pc]? = some (.step (.cmp fn a b) y n))
    (known : Along p policy sites ⟨q,pc,s⟩ ks m) (eq : Agree mask s t) :
    ∃ j u, advance p policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,j,s⟩ ks m) ∧
      Segment p policy ⟨q,j,s⟩ ks m ⟨q,dst,u⟩ ks m ∧ Agree final u t := by
  obtain ⟨_,shape⟩ := known.here.typed
  obtain ⟨x,left⟩ := shape.word fork.reads.1
  obtain ⟨v,right⟩ := shape.word fork.reads.2
  let j := if fn.eval x v then y else n
  have trail : Trail q sites final dst j := by unfold j; split <;> first | exact fork.yes | exact fork.no
  have step : advance p policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,j,s⟩ ks m) := by
    rw [performed (f := ⟨q,pc,s⟩) fetch rfl]
    simp only [perform,runOp,left,right,pure,Except.pure,bind,Except.bind,Except.map,j]
  obtain ⟨u,rest,agree⟩ := trail.run (known.after step) (eq.widen fork.wide)
  exact ⟨j,u,step,rest,agree⟩

/-- A jump can hide the destination only if the reader proves the step safe to skip. -/
def erasedSlot? : Op → Option Nat
  | .set d _ | .bin _ d .. | .select _ d .. | .countZeros _ d _ | .borrow d .. | .load d ..
  | .scalar d (.project ..) | .scalar d (.copy _) => some d
  | _ => none

private def route (facts : Point) (i : Instr) : Option (Nat × Option Nat) :=
  match normalized facts i with
  | .jump j => some (j,none)
  | .step op j _ => (erasedSlot? op).map fun d => (j,some d)
  | _ => none

private def writes (q : CheckedProc) (sites : Sites) (dst : Nat) : Nat → Nat → Option Hidden
  | 0,pc => if pc == dst then some [] else none
  | fuel+1,pc => do
    if dst == pc then return []
    let ins ← q.code[pc]?
    let (next,slot) ← route (sites pc) ins
    let positions ← writes q sites dst fuel next
    return slot.elim positions positions.insert

def changed (q : CheckedProc) (sites : Sites) (pc : Nat) (ins other : Instr) : Hidden :=
  match ins,other with
  | .step (.cmp ..) y n,.jump dst =>
    if normalized (sites pc) ins == other then [] else
      let arm := writes q sites dst q.code.size
      (arm y).getD [] ++ (arm n).getD []
  | _,_ => []

private def trace (q : CheckedProc) (sites : Sites) (mask : Hidden) (dst : Nat) :
    Nat → (pc : Nat) → Option (PLift (Trail q sites mask dst pc))
  | 0,pc => if h : dst = pc then some ⟨h ▸ .end_⟩ else none
  | fuel+1,pc => do
    if h : dst = pc then return ⟨h ▸ .end_⟩
    match fetch : (q.code[pc]? : Option Instr) with
    | none => none
    | some ins =>
      let point := sites pc
      let (next,_) ← route point ins
      let skipped ← checkPlaces mask (fun _ => mask) point ins (.jump next)
      let tail ← trace q sites mask dst fuel next
      return ⟨.skip fetch skipped.down tail.down⟩

def check (q : CheckedProc) (sites : Sites) (mask final : Hidden) (pc : Nat) (a b : Arg) (y n dst : Nat) :
    Option (PLift (Fork q sites mask final pc a b y n dst)) := do
  if ready : (WordOperand (sites pc).shape.get a ∧ WordOperand (sites pc).shape.get b) ∧ mask.covered final then
    let trail := trace q sites final dst q.code.size
    let left ← trail y
    let right ← trail n
    return ⟨ready.1,ready.2,left.down,right.down⟩
  none

end Convergence
end Vive.Compiler.Optimization
