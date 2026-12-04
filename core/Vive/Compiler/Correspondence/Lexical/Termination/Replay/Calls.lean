-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Decision
import Vive.Compiler.Correspondence.Lexical.Termination.Replay.Inspection

/-! Resolve a lexical procedure request and lend its actual operands.
    Its successor is fixed by the source declaration and independent
    of the external world. The pure interpreter stops its search
    if execution reaches an external request. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
namespace Replay
open Borrowed (Program Actuals Channel Admission)

def enter (p : Borrowed.Program) (env : Activation) (req : Request) (args : Packet) : Option (String × Actuals) := do
  let .procedure name loans := req | none
  let key ← env.local_.resolve name
  let d ← p key
  if !env.local_.decl.params.lends d.decl.params loans then none
  let xs ← d.decl.params.supply env.roots loans args
  return (key,xs)

def direct (p : Borrowed.Program) : Dispatch Activation Unit := fun env req args _ c _ =>
  ∃ key xs, enter p env req args = some (key,xs) ∧ c = start p key xs

def sender (p : Borrowed.Program) (g : Admission) (ch : Channel) := dispatch ((p.scheduled g).on ch)

theorem isolates (p : Borrowed.Program) (g : Admission) (ch : Channel) : Isolates (direct p) (sender p g ch) := by
  rintro env req args _ ⟨key,xs,h,rfl⟩ w c z
  cases req <;> try contradiction
  rename_i n ls
  cases k : env.local_.resolve n <;> simp [enter,k] at h
  rename_i name
  cases found : p name <;> simp [found] at h
  rename_i d
  cases grant : env.local_.decl.params.lends d.decl.params ls <;> simp [grant] at h
  cases args_ : d.decl.params.supply env.roots ls args <;> simp [args_] at h
  obtain ⟨rfl,rfl⟩ := h
  constructor
  · rintro ⟨_,_,_,hit,sel,_,actual,rfl,rfl⟩
    cases Option.some.inj (k.symm.trans hit)
    cases Option.some.inj (found.symm.trans sel)
    cases Option.some.inj (args_.symm.trans actual)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,k,found,grant,args_,rfl,rfl⟩

def inspect (p : Borrowed.Program) (n : String) (xs : Actuals) : Inspectable (start p n xs) :=
  match h : p n with
  | none => by rw [start,h]; exact .blocked
  | some d => match args : d.decl.params.read xs with
    | none => by simp only [start,h,args]; exact .blocked
    | some (words,roots) => by simp only [start,h,args]; exact invoke (ι := Activation) ⟨d,roots⟩ d.decl.body words

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
