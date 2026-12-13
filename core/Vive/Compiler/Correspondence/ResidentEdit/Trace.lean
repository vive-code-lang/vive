-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Reader
import Vive.Compiler.Correspondence.ResidentEdit.Values

/-! A local path contains only primitives and jumps. Its end is
    determined by its starting point and instruction count. The
    wrapper has one such path before dispatch and one after return. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference Library

structure Point where
  pc : Nat
  slots : Slots
  mem : Memory

def Point.frame (a : Point) (q : CheckedProc) : Machine.Frame := ⟨q,a.pc,a.slots⟩

inductive Direct (q : CheckedProc) (policy : RunPolicy) : Nat → Point → Point → Prop where
  | nil : Direct q policy 0 x x
  | jump (at_ : q.code[pc]? = some (.jump dst)) (rest : Direct q policy n ⟨dst,s,m⟩ finish) :
      Direct q policy (n+1) ⟨pc,s,m⟩ finish
  | step (at_ : q.code[pc]? = some (.step op y no)) (val : runOp policy s m op = .ok e)
      (rest : Direct q policy n ⟨if e.ok then y else no,e.slots,e.mem⟩ finish) :
      Direct q policy (n+1) ⟨pc,s,m⟩ finish

theorem Direct.unique (a : Direct q policy n x y) (b : Direct q policy n x z) : y = z := by
  induction a generalizing z with
  | nil => cases b; rfl
  | jump ins _ ih =>
    cases b with
    | jump other rest => cases ins.symm.trans other; exact ih rest
    | step other _ _ => cases ins.symm.trans other
  | step ins val _ ih =>
    cases b with
    | jump other _ => cases ins.symm.trans other
    | step other effect rest =>
      cases ins.symm.trans other
      cases Except.ok.inj (val.symm.trans effect)
      exact ih rest

theorem Direct.execution (path : Direct q policy n x y) :
    Provider.Execution g policy oracle (x.frame q) ks x.mem host result memory_ final ↔
      Provider.Execution g policy oracle (y.frame q) ks y.mem host result memory_ final := by
  induction path with
  | nil => rfl
  | @jump pc _ dst s m _ site _ ih =>
    have hop : Machine.advance g policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,dst,s⟩ ks m) := by
      simp [Machine.advance,site,pure,Except.pure]
    exact (Provider.Execution.after hop).trans ih
  | step ins val _ ih => exact (Provider.Execution.after (Library.advance_step ins val)).trans ih

def Given.point (u : Given b) (pc : Nat) (s : Frame) (m : Nat) := Point.mk pc (u.env.slots s) (u.env.memory m)

structure Trace (b : Case) (q : CheckedProc) (start : Given b → Point) where
  pc : Nat
  slots : Frame
  memory : Nat
  count : Nat
  run : ∀ u, Direct q u.x.policy count (start u) (u.point pc slots memory)

abbrev From (b : Case) (q : CheckedProc) (pc : Nat) (s : Frame) (m : Nat) := Trace b q (Given.point · pc s m)

private def here : From b q pc s m := ⟨pc,s,m,0,fun _ => .nil⟩

def follow (b : Case) (p : Checked) (q : CheckedProc) : Nat → (pc : Nat) → (s : Frame) → (m : Nat) → Option (From b q pc s m)
  | 0,_,_,_ => none
  | fuel+1,pc,s,m =>
    match site : q.code[pc]? with
    | some (.ret _) => some here
    | some (.jump dst) => do
      let next ← follow b p q fuel dst s m
      return ⟨_,_,_,next.count+1,fun u => .jump site (next.run u)⟩
    | some (.step op y n) => do
      -- A separate test keeps Lean from specializing the effect reader per Op constructor.
      if op matches .call .. then return here
      if let some effect := (b.reader p).effect? op s m then
        let next ← follow b p q fuel (if effect.ok then y else n) effect.out effect.final
        return ⟨_,_,_,next.count+1,fun u => .step site (effect.sound u) (next.run u)⟩
      -- A refused selection can release captured state before returning.
      -- The refusal reader verifies this suffix against the exit mask.
      if op matches .drop _ then return here
      if same : n = y then
        let out ← b.exchanged? op s m
        let next ← follow b p q fuel y out.val m
        return ⟨next.pc,next.slots,next.memory,next.count+1,fun u => by
          obtain ⟨ok,run⟩ := out.property u
          apply Direct.step site run
          simpa only [same,ite_self] using next.run u⟩
      none
    | _ => none

def Given.entry (q : CheckedProc) (u : Given b) := Point.mk 0 (entrySlots q (u.x.args b.n)) u.x.mem

def enter (b : Case) (p : Checked) (q : CheckedProc) : Option (Trace b q (Given.entry q)) := do
  let n := q.decl.locals.length
  if empty : VacantLocals q n then
    let s ← follow b p q q.code.size 0 (b.args.enter n) 0
    return ⟨s.pc,s.slots,s.memory,s.count,fun u => by
      have same : u.entry q = u.point 0 (b.args.enter n) 0 := by
        unfold Given.entry Given.point
        rw [Adapter.Env.enter _ _ empty,Given.args]
        rfl
      rw [same]
      exact s.run u⟩
  else none

end Vive.Compiler.Correspondence.ResidentEdit
