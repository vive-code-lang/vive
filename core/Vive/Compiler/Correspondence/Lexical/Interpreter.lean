-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Program
import Vive.Compiler.Correspondence.Lexical.Runner
import Vive.Compiler.Correspondence.Regions.Evaluator

/-! A concrete interpretation of a block follows its lexical scope and
    records each completed request. The evaluation budget bounds loop
    iterations along a nested path. The relational specification covers
    all finite paths. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Answerer := Request → List UInt64 → Option (Option Packet)
def permits (p : Answerer) (e : Event) := p e.request e.args = some e.answer
abbrev Interpreter (r : Region Event α β) := Region.Evaluator permits r

def Computation.execute (p : Answerer) : Computation α → Option (List Event × α)
  | .done x => some ([],x)
  | .early _ => none
  | .ask n args k => do
    let reply ← p n args
    let (log,v) ← execute p (k reply)
    return (⟨n,args,reply⟩::log,v)

theorem Computation.execute_sound {task : Computation α} (h : task.execute p = some (log,x)) :
    task.Run log x ∧ Region.Allowed (permits p) log := by
  induction task generalizing log x with
  | early _ => cases h
  | done a => cases h; exact ⟨.done,by simp [Region.Allowed]⟩
  | ask n args k ih =>
    cases r : p n args with
    | none => simp [execute,r] at h
    | some reply =>
      cases s : (k reply).execute p with
      | none => simp [execute,r,s] at h
      | some pair =>
        obtain ⟨l,b⟩ := pair
        simp [execute,r,s] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨src,allowed⟩ := ih reply s
        exact ⟨.ask src,List.forall_mem_cons.mpr ⟨r,allowed⟩⟩

theorem Computation.Run.execute {task : Computation α} (run : task.Run log x) (ok : Region.Allowed (permits p) log) :
    task.execute p = some (log,x) := by
  induction run with
  | done => rfl
  | ask _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    dsimp [permits] at head
    simp [Computation.execute,head,ih tail]

private def selectResult : Option (List Event × Option β) → Option (List Event × β)
  | some (log,some v) => some (log,v)
  | _ => none

private theorem selectResult_iff : selectResult x = some (tr,v) ↔ x = some (tr,some v) := by
  rcases x with _|⟨_,_|v⟩ <;> simp [selectResult]

def Runner.interpreter (r : Runner run) : Interpreter run where
  exec n p a := selectResult ((r.task n a).execute p)
  sound := fun eq => by
    obtain ⟨src,permitted⟩ := Computation.execute_sound (selectResult_iff.mp eq)
    exact ⟨r.sound src,permitted⟩
  enough := fun known => by
    obtain ⟨n,large⟩ := r.enough known
    exact ⟨n,fun h valid => selectResult_iff.mpr ((large h).execute valid)⟩

def Block.interpreter (b : Block) : Interpreter b.run := b.runner.interpreter
def Procedure.interpreter (p : Procedure) : Interpreter p.run := p.runner.interpreter

abbrev Output := List Event × Option Packet

private def publish : Option (List Event × Flow) → Option Output
  | some (log,.inr (.answer r)) => some (log,r)
  | _ => none

@[simp] private theorem published : publish x = some (log,v) ↔ x = some (log,.inr (.answer v)) := by
  rcases x with _ | ⟨l,_|(n|n|w)⟩ <;> simp [publish]

def Procedure.execute (p : Procedure) (fuel : Nat) (reply : Answerer) (args : List UInt64) : Option Output :=
  publish (p.interpreter.exec fuel reply args)

theorem Procedure.sound {p : Procedure} (h : p.execute k reply args = some (log,r)) :
    p.yields args log r ∧ Region.Allowed (permits reply) log :=
  p.interpreter.sound (published.mp h)

theorem Procedure.enough {p : Procedure} (h : p.yields args log r) :
    ∃ n, ∀ {k reply}, n ≤ k → Region.Allowed (permits reply) log → p.execute k reply args = some (log,r) := by
  obtain ⟨n,b⟩ := p.interpreter.enough h
  exact ⟨n,fun hk allowed => published.mpr (b hk allowed)⟩

end Vive.Compiler.Correspondence.Lexical
