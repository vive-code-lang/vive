-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing

/-! Match each C length comparison with the declared live source
    slots. A guarded copy is checked with exactly the conditions
    derived from the prologue that calls it. An ordinary call to
    that same symbol has a separate, unconditional member. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Vars)
open C.Scalar (Expr)
variable {p : Checked} {texts : List String}

def admitted (d : Proc) (owner limit : Nat) :=
  (d.args[owner]?).any (fun a => a.live && a.ty.isByteView) ∧ (d.args[limit]?).any (fun a => a.live && a.ty == .word)
instance : Decidable (admitted d o k) := by unfold admitted; infer_instance

inductive Conditions (d : Proc) (vars : Vars) : Expr → Gates → Prop where
  | bound (left : ViewC.reads vars (.reg i) x) (right : ViewC.length vars j y) (live : admitted d j i) :
      Conditions d vars (.binary .le x y) [(j,i)]
  | both (l : Conditions d vars x gs) (r : Conditions d vars y hs) :
      Conditions d vars (.andAlso x y) (gs ++ hs)

def conditions (d : Proc) (vars : Vars) (e : Expr) : Option {gs // Conditions d vars e gs} :=
  match e with
  | .binary .le (.load (.outer x)) (.load (.outer (.field y "len"))) =>
    match l : C.Views.word? vars x, r : C.Views.view? vars y with
    | some i,some j => if ok : admitted d j i then some ⟨[(j,i)],.bound l r ok⟩ else none
    | _,_ => none
  | .andAlso x y => do
    let l ← conditions d vars x
    let r ← conditions d vars y
    return ⟨l.val ++ r.val,.both l.property r.property⟩
  | _ => none

abbrev Version := Key × Gates
abbrev Member.version (f : Member p texts) : Version := (f.key,f.gates)
abbrev Member.forward (f : Member p texts) := f.definition.func.forward

def Member.alternate (f : Member p texts) : Option Version := do
  let t ← f.forward
  let test ← conditions f.proc.decl f.worker.params t.condition
  return ((f.key.1,t.target),test.val)

structure Interface (f g : Member p texts) : Prop where
  proc : g.proc = f.proc
  params : g.worker.params = f.worker.params
  vars : g.worker.vars = f.worker.vars

theorem Interface.refl (f : Member p texts) : Interface f f := ⟨rfl,rfl,rfl⟩

inductive Dispatches (all : List (Member p texts)) (f : Member p texts) : Prop where
  | plain (absent : f.forward = none)
  | guarded {t : C.Views.Tail} (found : f.forward = some t) (g : Member p texts) (mem : g ∈ all) (name : g.key.2 = t.target)
      (plain : g.forward = none) (ok : Interface f g) (test : Conditions f.proc.decl f.worker.params t.condition g.gates)

def dispatches (all : List (Member p texts)) (f : Member p texts) : Result (PLift (Dispatches all f)) :=
  match h : f.forward with
  | none => .ok ⟨.plain h⟩
  | some tail => do
    let some ⟨gates,test⟩ := conditions f.proc.decl f.worker.params tail.condition | throw s!"{f.key.1}: unrecognized entry condition"
    match seen : all.find? (·.version == ((f.key.1,tail.target),gates)) with
    | none => throw s!"{f.key.1}: missing alternate {tail.target}"
    | some g =>
      have key : g.version = ((f.key.1,tail.target),gates) := by simpa using List.find?_some seen
      have source : g.key.1 = f.key.1 := congrArg (·.1.1) key
      have target : g.key.2 = tail.target := congrArg (·.1.2) key
      have names : g.gates = gates := congrArg Prod.snd key
      have proc : g.proc = f.proc := Option.some.inj (g.found.symm.trans (by rw [source,f.found]))
      if ok : g.forward.isNone ∧ g.worker.params = f.worker.params ∧ g.worker.vars = f.worker.vars then
        return ⟨.guarded h g (List.mem_of_find?_eq_some seen) target (Option.isNone_iff_eq_none.mp ok.1)
          ⟨proc,ok.2.1,ok.2.2⟩ (names.symm ▸ test)⟩
      throw s!"{f.key.1}: incompatible alternate {tail.target}"

end Vive.Core.Native.ViewC.Group
