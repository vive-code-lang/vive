-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Dispatch
import Vive.Compiler.Correspondence.Lexical.SmallStep.Safety
import Vive.Compiler.Correspondence.Lexical.Borrowed.Evaluator

/-! A lexical execution either yields a result, reaches a blocked
    command, or takes infinitely many steps. Functional replies fix
    its path. On inputs with progress, divergence is equivalent to
    exhaustion of the ordinary lexical evaluator at every budget. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
open Borrowed (Channel Executable Actuals)
variable {ch : Channel} {p : Borrowed.Program ch}

structure Exclusive (c : Channel) : Prop where
  call : ∀ {f args m v s w t}, c.external f args m v s → c.external f args m w t → v = w ∧ s = t
  choose : ∀ {grant m v s w t}, c.launch grant m v s → c.launch grant m w t → v = w ∧ s = t

theorem Exclusive.executable [Executable ch] : Exclusive ch where
  call := by
    intro f args m v s w t a b
    have first := (Executable.received (ch := ch) f args m v s).mpr a
    have second := (Executable.received (ch := ch) f args m w t).mpr b
    exact Prod.mk.inj (Option.some.inj (first.symm.trans second))
  choose := by
    intro grant m v s w t a b
    have one := (Executable.admitted (ch := ch) grant m v s).mpr a
    have two := (Executable.admitted (ch := ch) grant m w t).mpr b
    exact Prod.mk.inj (Option.some.inj (one.symm.trans two))

private theorem immediate (single : Exclusive ch) {i : Activation}
    (a : replies p (p.tree 0) i ⟨req,args,v⟩ m s)
    (b : replies p (p.tree 0) i ⟨req,args,w⟩ m t) : v = w ∧ s = t := by
  cases req
  case procedure =>
    obtain ⟨_,_,_,_,_,_,_,bad⟩ := a
    contradiction
  case launch => exact single.choose a b
  case access =>
    obtain ⟨_,_,get,run⟩ := a
    obtain ⟨_,_,same,other⟩ := b
    cases Option.some.inj (get.symm.trans same)
    exact Prod.mk.inj (run.symm.trans other)
  case foreign => exact single.call a b

theorem fixed (single : Exclusive ch) : Functional (dispatch p) := by
  constructor
  intro site req args m _ _ _ _ h other
  cases req
  case procedure =>
    obtain ⟨_,_,_,key,found,_,actuals,rfl,rfl⟩ := h
    obtain ⟨_,_,_,k,s,_,a,rfl,rfl⟩ := other
    cases Option.some.inj (key.symm.trans k)
    cases Option.some.inj (found.symm.trans s)
    cases Option.some.inj (actuals.symm.trans a)
    exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨_,a,rfl⟩ := h
    obtain ⟨_,b,rfl⟩ := other
    obtain ⟨rfl,rfl⟩ := immediate single a b
    exact ⟨rfl,rfl⟩

theorem functional [Executable ch] : Functional (dispatch p) := fixed .executable

def Ready (p : Borrowed.Program ch) (k : String) (args : Actuals) (m : ch.carrier) :=
  Progress (dispatch p) (start p k args) m

def Diverges (p : Borrowed.Program ch) (k : String) (args : Actuals) (m : ch.carrier) :=
  Endless (dispatch p) (start p k args) m

def Converges (p : Borrowed.Program ch) (k : String) (args : Actuals) (m : ch.carrier) :=
  ∃ v z, p.produces k args m v z

def Exhausted (p : Borrowed.Program ch) [Executable ch] (key : String) (args : Actuals) (m : ch.carrier) :=
  ∀ n, p.evaluate n key args m = none

theorem finite [Executable ch] : Returns p name args m v z ↔ ∃ n tr, p.evaluate n name args m = some (tr,v,z) :=
  returns_iff.trans Borrowed.Program.evaluate_iff

theorem exhausted_iff [Executable ch] : Exhausted p k xs m ↔ ¬Converges p k xs m := by
  constructor
  · rintro empty ⟨_,_,run⟩
    obtain ⟨n,_,h⟩ := Borrowed.Program.evaluate_iff.mp run
    rw [empty n] at h
    cases h
  · intro no n
    cases v : p.evaluate n k xs m
    · rfl
    · rename_i x
      obtain ⟨tr,out,z⟩ := x
      exact (no ⟨_,_,Borrowed.Program.evaluate_iff.mpr ⟨n,tr,v⟩⟩).elim

theorem Ready.diverges_iff [Executable ch] (r : Ready p k xs m) : Diverges p k xs m ↔ ¬Converges p k xs m := by
  have h : Diverges p k xs m ↔ ¬∃ v z, Returns p k xs m v z := Progress.iff r functional
  simpa only [returns_iff,Converges] using h

theorem Ready.exhausted_iff [Executable ch] (r : Ready p k xs m) : Exhausted p k xs m ↔ Diverges p k xs m :=
  SmallStep.exhausted_iff.trans r.diverges_iff.symm

end SmallStep

end Vive.Compiler.Correspondence.Lexical
