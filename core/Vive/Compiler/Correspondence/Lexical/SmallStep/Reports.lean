-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Origin
import Vive.Core.Reference.Provider.Prefix

/-! The request witness can be reported on an ordinary provider
    prefix starting from the selected procedure's public arguments. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
namespace Requested
open Core Core.Reference
open Region.Reference (World Local activation actual)
open Region (Walk)
open Region.Reference (step)
variable {σ : Type} {oracle : Provider.Oracle σ} {watch : Watcher σ}

def Pending (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (watch : Watcher σ)
    (q : CheckedProc) (xs : Slots) (m : Memory) (host : σ) :=
  ∃ f ks mem state, Provider.Prefix g policy oracle q xs m host f ks mem state ∧
    raisedAt (native g watch) (.next f [] mem,state)

def Malformed (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (xs : Slots) (m : Memory) (host : σ) :=
  ∃ f ks mem state, Provider.Prefix g policy oracle q xs m host f ks mem state ∧ unexpected g policy f (mem,state)

private def Reports (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (watch : Watcher σ)
    (q : CheckedProc) (xs : Slots) (m : Memory) (host : σ) :=
  ∃ f ks mem state, Provider.Prefix g policy oracle q xs m host f ks mem state ∧ directAt g policy watch (.next f [] mem,state)

private def prefixAt (g : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (q : CheckedProc) (xs : Slots) (m : Memory) (h : σ) : Region.Reference.State σ → Prop
  | (.next f ks s,t) => Provider.Prefix g policy oracle q xs m h f ks s t
  | (.stop ..,_) => True

private theorem prefixAfter (h : prefixAt g policy oracle q xs m a x) (s : step g policy oracle x tr y) :
    prefixAt g policy oracle q xs m a y := by
  rcases x with ⟨_|⟨f,ks,mem⟩,st⟩
  · cases s
  rcases y with ⟨_|⟨f',ks',mem'⟩,st'⟩
  · exact True.intro
  · exact Provider.Prefix.next h s.2

private theorem prefixLookup (path : Walk (step g policy oracle) n x events y) (seed : prefixAt g policy oracle q xs m a x) :
    prefixAt g policy oracle q xs m a y := by
  induction path with
  | nil => exact seed
  | cons s _ rec => exact rec (prefixAfter seed s)

private theorem reported : Possible g policy oracle watch (.next (Machine.frame q xs) [] m,h) ↔ Reports g policy oracle watch q xs m h := by
  constructor
  · rintro ⟨_,⟨_|⟨f,ks,s⟩,t⟩,path,here⟩
    · cases here
    · exact ⟨f,ks,s,t,prefixLookup (q := q) (xs := xs) (m := m) (a := h) path Provider.Prefix.begin,here⟩
  · rintro ⟨f,ks,s,t,path,hit⟩
    have chain {f ks mem st} (p : Provider.Prefix g policy oracle q xs m h f ks mem st) :
        ∃ n, Walk (step g policy oracle) n (.next (Machine.frame q xs) [] m,h) [] (.next f ks mem,st) := by
      induction p with
      | begin => exact ⟨0,.nil⟩
      | next _ move rec =>
        obtain ⟨n,pre⟩ := rec
        exact ⟨n+1,pre.append (.cons (left := []) ⟨rfl,move⟩ .nil)⟩
    obtain ⟨_,w⟩ := chain path
    exact ⟨_,_,w,hit⟩

theorem Possible.prefix_ : Possible g policy oracle watch (.next (Machine.frame q xs) [] m,h) ↔
    Pending g policy oracle watch q xs m h ∨ Malformed g policy oracle q xs m h := by
  rw [reported]
  constructor
  · rintro ⟨f,ks,s,t,path,seen⟩
    rcases (classified (w := (s,t))).mp seen with here|bad
    · exact .inl ⟨f,ks,s,t,path,here⟩
    · exact .inr ⟨f,ks,s,t,path,bad⟩
  · rintro (⟨f,ks,s,t,path,seen⟩|⟨f,ks,s,t,path,bad⟩)
    · exact ⟨f,ks,s,t,path,(classified (w := (s,t))).mpr (.inl seen)⟩
    · exact ⟨f,ks,s,t,path,(classified (w := (s,t))).mpr (.inr bad)⟩

end Requested

end SmallStep

end Vive.Compiler.Correspondence.Lexical
