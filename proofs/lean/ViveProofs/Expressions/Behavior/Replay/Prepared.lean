-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Replay.Only

/-! A prepared request has one operation and argument vector.
    Retain the caller frame at that point for comparing two
    executions with the same native history. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Replay
open Reference.Machine (findProc)
variable {o u : Provider.Oracle σ} {f : Machine.Frame} {w z : World σ} {ports : Interface α}

def Prepared (g : Checked) (f : Machine.Frame) (key : NativeLeaf) (args : Slots) :=
  ∃ name types ix windows yes no parents d, f.proc.code[f.pc]? = some (.step (.call name types ix windows) yes no) ∧
    prepareCall f.slots ix windows = .ok (some (args,parents)) ∧ findProc g name = .ok d ∧ d.decl.nativeLeaf = some key

theorem Prepared.unique (first : Prepared g f key xs) (second : Prepared g f leaf ys) : key = leaf ∧ xs = ys := by
  obtain ⟨_,_,_,_,_,_,_,_,a,h,t,x⟩ := first
  obtain ⟨_,_,_,_,_,_,_,_,b,k,s,y⟩ := second
  cases Option.some.inj (a.symm.trans b)
  cases Option.some.inj (Except.ok.inj (h.symm.trans k))
  cases Except.ok.inj (t.symm.trans s)
  exact ⟨Option.some.inj (x.symm.trans y),rfl⟩

def Missing (o : Provider.Oracle σ) (key : NativeLeaf) (args : Slots) (z : World σ) :=
  ∀ out h, ¬o key args z.1 z.2 out h

theorem Prepared.missing (here : Prepared g f key args) :
    Provider.Blocked g policy o f ks m h ↔ Missing o key args (m,h) := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,c,d⟩ := here
  exact Provider.Blocked.native_iff a b c d

theorem Prepared.end_ (here : Prepared g f key args) : Provider.Blocked g policy (only xs) f ks m (h,xs) :=
  here.missing.mpr fun _ _ => exhausted

theorem pending :
    Pending g policy o (Protocol.atRequest key args z) q xs w.1 w.2 ↔
      ∃ f ks, Provider.Prefix g policy o q xs w.1 w.2 f ks z.1 z.2 ∧ Prepared g f key args := by
  constructor
  · rintro ⟨f,ks,m,k,path,_,_,_,_,_,_,_,_,a,b,_,_,c,d,rfl,rfl,rfl⟩
    exact ⟨f,ks,path,_,_,_,_,_,_,_,_,a,b,c,d⟩
  · rintro ⟨f,ks,path,_,_,_,_,_,_,_,_,a,b,c,d⟩
    exact ⟨f,ks,_,_,path,_,_,_,_,_,_,_,_,a,b,_,_,c,d,rfl,rfl,rfl⟩

theorem asked : reference g policy o q ports w (.at_ xs (.request key args) z) ↔
    ∃ f ks, Provider.Prefix g policy (logging o) q ports.args w.1 (w.2,[]) f ks z.1 (z.2,xs) ∧ Prepared g f key args :=
  pending (w := recorded w []) (z := recorded z xs)

theorem waiting : reference g policy o q ports w (.at_ xs .blocked z) ↔
    ∃ f ks, Provider.Prefix g policy (logging o) q ports.args w.1 (w.2,[]) f ks z.1 (z.2,xs) ∧
      Provider.Blocked g policy (logging o) f ks z.1 (z.2,xs) :=
  Provider.Interrupted.blocked_iff

theorem unanswered : Missing (logging o) key args (recorded z xs) ↔ Missing o key args z := by
  constructor
  · intro no out k yes
    exact no out (k,xs ++ contents key args z.1 z.2 out k) ⟨yes,rfl⟩
  · intro no out k yes
    exact no out k.1 yes.1

end Replay

end ViveProofs.Expressions.Behavior
