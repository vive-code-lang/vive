-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Plan

/-! An observed storage instruction is interpreted by runOp on
    its operative argument. The reader justifies the exact
    writes back into the original physical frame. -/
namespace Vive.Core.Reference.Library.Dialogue

open Provider (Execution Oracle)
open Machine (Stop)

def primitive (op : Primitive) (args : Cells) (yes no : Script) :=
  Script.call (.primitive op) args (.uniform #[]) yes no

theorem emptyProfile : ((Replies.uniform #[]).on ok).holds args slots := by
  simp [Replies.on_uniform,Layout.holds]

variable {e : Env} {q : CheckedProc} {op : Op} {prim : Primitive} {oracle : Oracle σ}

theorem Supplied.afterPrimitive (given : Supplied p oracle (primitive prim args y n) e host)
    (h : runOp e.policy (e.slots args) e.mem prim.code = .ok out) :
    Supplied p oracle (if out.ok then y else n) (e.bind out.slots out.mem) host := by
  obtain ⟨ok,slots,eq,_,valid⟩ := given _ _ _ ⟨out,h,rfl,rfl,rfl⟩
  cases eq
  cases z : out.ok <;> simpa [z] using valid

theorem Then.afterPrimitive : Then ending p oracle (primitive prim args y n) e host stop mem k ↔
    ∃ out, runOp e.policy (e.slots args) e.mem prim.code = .ok out ∧
      Then ending p oracle (if out.ok then y else n) (e.bind out.slots out.mem) host stop mem k := by
  rw [primitive,Then.call]
  constructor
  · rintro ⟨ok,slots,_,_,⟨out,raw,eq,rfl,rfl⟩,_,tail⟩
    cases eq
    exact ⟨out,raw,tail⟩
  · rintro ⟨out,h,tail⟩
    exact ⟨out.ok,out.slots,_,_,⟨out,h,rfl,rfl,rfl⟩,emptyProfile,tail⟩

def patch (s : Bool → Cells) (e : Env) (out : Reference.Effect) :=
  {out with slots := (e.bind out.slots out.mem).slots (s out.ok)}

structure Action (op : Op) (s : Cells) where
  prim : Primitive
  args : Cells
  after : Bool → Cells
  plain : ∀ name ts args ws, op ≠ .call name ts args ws
  apply : ∀ e : Env, runOp e.policy (e.slots s) e.mem op =
    (runOp e.policy (e.slots args) e.mem prim.code).map (patch after e)

private theorem step {f : Machine.Frame} (site : f.proc.code[f.pc]? = some (.step op y n))
    (plain : ∀ name ts args ws, op ≠ .call name ts args ws) :
    Execution p policy oracle f stack m h stop mem k ↔
      ∃ out, runOp policy f.slots m op = .ok out ∧
        Execution p policy oracle ⟨f.proc,if out.ok then y else n,out.slots⟩ stack out.mem h stop mem k := by
  constructor
  · intro path
    obtain ⟨_,_,edge,tail⟩ := Execution.first.mp path
    cases edge with
    | foreign call => cases call with | dispatch loc _ _ _ _ => rw [site] at loc; cases loc; exact (plain _ _ _ _ rfl).elim
    | ordinary raw =>
      have advanced : Machine.advance p policy f stack m =
          (runOp policy f.slots m op).map (fun out => .next ⟨f.proc,if out.ok then y else n,out.slots⟩ stack out.mem) := by
        cases op <;> first | exact (plain _ _ _ _ rfl).elim | simp only [Machine.advance,site]; rfl
      rw [advanced] at raw
      cases effect : runOp policy f.slots m op <;> simp [effect,Except.map] at raw
      cases raw
      exact ⟨_,rfl,tail⟩
  · rintro ⟨out,run,tail⟩
    exact .next (.ordinary (Library.advance_step site run)) tail

def Plan.action (loc : q.code[pc]? = some (.step op y n)) (step_ : Action op s)
    (rest : ∀ ok, Plan p q (if ok then y else n) (step_.after ok) (stack.map Saved.prior) ending) :
    Plan p q pc s stack ending where
  script := primitive step_.prim step_.args (rest true).script (rest false).script
  follows := by
    intro σ oracle e host stop mem final supplied
    have choice (ok : Bool) : (if ok then (rest true).script else (rest false).script) =
        (rest ok).script := by cases ok <;> rfl
    rw [Dialogue.step (f := site q pc s e) loc step_.plain,Then.afterPrimitive]
    have here : (site q pc s e).slots = e.slots s := rfl
    rw [here,step_.apply]
    cases h : runOp e.policy (e.slots step_.args) e.mem step_.prim.code with
    | error err => simp [Except.map]
    | ok out =>
      have provided := supplied.afterPrimitive h
      rw [choice] at provided
      have tail := (rest out.ok).follows (stop := stop) (mem := mem) (final := final) provided
      rw [Env.older] at tail
      simp only [Except.map,Except.ok.injEq,exists_eq_left',choice]
      exact tail

end Vive.Core.Reference.Library.Dialogue
