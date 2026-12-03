-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Provenance

/-! A comparison that tests a sum against one of its addends
    refers to the same dynamic addition. Rewind both physical values
    to that operation and identify the actual addend there. -/
namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

private def parents (pc : Nat) (site : Site) (old : Arg) (left : Bool) (d : Binding) (a b : Word) :=
  .equal pc old (site.lowerWord (if left then a else b)) :: inputs pc site (.bin .add d a b)

private theorem formed (made : (here c pc).instruction = .step (.bin .add d a b) i j)
    (pass_ : exit == .success) (write : total = .reg d.home) (source_ : rewind plan (here c pc) exit part = some old) :
    Explains c plan pc exit (.sum dst pc left part total) (parents pc (here c pc) old left d a b) := by
  intro s t prior tx d' a' b' i' j' hit x y earlier now
  cases (IR.Instruction.step.inj (made.symm.trans hit)).1
  have got := tx.rewind source_ earlier
  have same : Same s old ((here c pc).lowerWord (if left then a else b)) := prior _ (.head _) rfl
  have named : Present c pc s (inputs pc (here c pc) (.bin .add d a b)) := prior.weaken (fun _ m => .tail _ m)
  obtain ⟨_,_,_,raw,ok,rfl⟩ := tx.primitive _ _ _ made rfl
  rw [write] at now
  obtain ⟨u,v,first,last,out⟩ := calculates raw (ok.trans pass_) (by simp [writes]) now
  refine ⟨u,v,unguard (read named (.tail _ (.head _)) first),unguard (read named (.head _) last),?_,out⟩
  cases left
  · exact .inr (same _ _ got last)
  · exact .inl (same _ _ got first)

private def sum (c : Context) (plan : CallFrame.Plan) (pc : Nat) (exit : Exit)
    (dst producer : Nat) (left : Bool) (part total : Arg) :
    Option {deps // Explains c plan pc exit (.sum dst producer left part total) deps} := do
  let site := here c pc
  match src : rewind plan site exit part with
  | none => none
  | some old =>
    if birth : producer = pc ∧ (exit == .success) then
      match op : site.instruction with
      | .step (.bin .add d a b) .. =>
        if fresh : total = .reg d.home then
          return ⟨parents pc site old left d a b,by rw [birth.1]; exact formed op birth.2 fresh src⟩
      | _ => pure ()
    match prev : rewind plan site exit total with
    | none => none
    | some oldTotal =>
      return ⟨[.sum pc producer left old oldTotal],fun _ _ prior tx d u v i j at_ x y px ty =>
        prior _ (.head _) rfl d u v i j at_ x y (tx.rewind src px) (tx.rewind prev ty)⟩

def explain (c : Context) (plan : CallFrame.Plan) (pc : Nat) (exit : Exit) :
    (d : Need) → Option {deps // Explains c plan pc exit d deps}
  | ⟨dst,.value slot v⟩ => named c plan pc exit dst slot v
  | ⟨dst,.equal a b⟩ => equal c plan pc exit dst a b
  | ⟨dst,.sum producer side part total⟩ => sum c plan pc exit dst producer side part total

end ViveProofs.Optimization.WordFacts.Physical
