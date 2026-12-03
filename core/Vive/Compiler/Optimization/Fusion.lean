-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Inlined
import Vive.Core.Optimize.LiteralBranches

/-! The emitter can select a literal without entering either of the
two assignments. Replay the chosen arm and its final jump when the
optimized graph represents the complete region by a single select. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine

def external (p : Checked) (name : String) := (p.findProc? name).any (·.decl.nativeLeaf.isSome)

def opaqueCall (p : Checked) : Instr → Bool
  | .step (.call name ..) .. => external p name
  | _ => false

/-- A summary of an ordinary source sequence. Executing the action
reproduces its slots, memory and continuation in one instruction. -/
structure Expansion (p : Checked) (q : CheckedProc) (size : Nat) (ins : Instr) where
  action : Op
  yes : Nat
  no : Nat
  internal : opaqueCall p ins = false
  replay : ∀ {pc slots stack m policy out}, q.code[pc]? = some ins → slots.size = size →
    runOp policy slots m action = .ok out →
    ∃ f ks n, advance p policy ⟨q,pc,slots⟩ stack m = .ok (.next f ks n) ∧
      Segment p policy f ks n ⟨q,if out.ok then yes else no,out.slots⟩ stack out.mem

def Expansion.inlined (plan : InlineAccess.Expansion p name args size) :
    Expansion p q size (.step (.call name [] args []) y n) where
  action := plan.action
  yes := y
  no := n
  internal := by simp only [opaqueCall,external,plan.resolved,Option.any_some,plan.local_,Option.isSome_none]
  replay := by
    intro pc s ks m policy out site valid run
    obtain ⟨f,stack,opened,seq⟩ := plan.expand (f := ⟨q,pc,s⟩) (stack := ks) valid site run
    exact ⟨f,stack,m,opened,seq⟩

variable {form : LiteralBranches.Form}

def selection (sel : LiteralBranches.Select q y n form) (fn : Cmp) (a b : Arg) : Op :=
  .select fn sel.onTrue.dst a b (form.arg sel.onTrue.value) (form.arg sel.onFalse.value)

def selected (sel : LiteralBranches.Select q y n) (fn : Cmp) (a b : Arg) : Instr :=
  .step (selection sel fn a b) sel.onTrue.finish sel.onTrue.finish

private theorem last (hop : LiteralBranches.Hop q pc finish) :
    Segment p policy ⟨q,pc,s⟩ ks m ⟨q,finish,s⟩ ks m := by
  cases hop with
  | stay => exact .nil
  | jump hit =>
    refine .cons ?_ .nil
    simp only [advance,hit,pure,Except.pure]

private theorem written (arm : LiteralBranches.Arm q pc form) (read : readArg s (form.arg arm.value) = .ok x) :
    Segment p policy ⟨q,pc,s⟩ ks m ⟨q,arm.finish,s.set! arm.dst (some (.word x))⟩ ks m := by
  obtain ⟨next,_,site,tail⟩ := arm.source
  refine .cons ?_ (last tail)
  simp [advance,site,runOp,read,pure,Except.pure,bind,Except.bind]

def Expansion.literals (sel : LiteralBranches.Select q y n form) :
    Expansion p q size (.step (.cmp fn a b) y n) where
  action := selection sel fn a b
  yes := sel.onTrue.finish
  no := sel.onTrue.finish
  internal := rfl
  replay := by
    intro pc s ks m policy out site _ raw
    obtain ⟨u,left,next⟩ := Result.bind_ok raw
    obtain ⟨v,right,pick⟩ := Result.bind_ok next
    let j := if fn.eval u v then y else n
    have first : advance p policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,j,s⟩ ks m) := by
      simp [advance,site,runOp,left,right,j,bind,Except.bind,pure,Except.pure]
    refine ⟨_,_,_,first,?_⟩
    dsimp only at pick
    obtain ⟨_,read,ret⟩ := Result.bind_ok pick
    cases ret
    cases h : fn.eval u v <;> simp only [h,Bool.false_eq_true,↓reduceIte] at read
    · simpa [j,h,sel.sameSlot,sel.sameFinish] using (written (p := p) (s := s) sel.onFalse read)
    · simpa [j,h] using (written (p := p) (s := s) sel.onTrue read)

end Vive.Compiler.Optimization
