-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Spec
import ViveProofs.Expressions.History.Supply

/-! A finite history retains the evidence needed to replay
    a prefix or a completed execution with another provider.
    Earlier machine states carry prefixes of that history. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Replay
variable {o u : Provider.Oracle σ} {a b : σ × Log σ}

def Offers (o : Provider.Oracle σ) (log : Log σ) := ∀ e ∈ log, History.admits o e

@[simp] theorem offers_nil : Offers o [] := by simp [Offers]

structure Extends (o : Provider.Oracle σ) (start stop : Log σ) : Prop where
  earlier : start <+: stop
  given : Offers o start → Offers o stop

private theorem refl : Extends o xs xs := ⟨List.prefix_rfl,id⟩

private theorem together (a : Extends o xs ys) (b : Extends o ys zs) : Extends o xs zs :=
  ⟨a.earlier.trans b.earlier,b.given ∘ a.given⟩

theorem changeLog (h : Provider.Step g policy (logging o) f ks m a next b) : Extends o a.2 b.2 := by
  cases h with
  | ordinary _ => exact refl
  | foreign call =>
    cases call with
    | dispatch _ _ _ _ reply =>
      rw [reply.2]
      refine ⟨⟨_,rfl⟩,?_⟩
      intro first e mem
      rcases List.mem_append.mp mem with old | new
      · exact first e old
      · cases List.mem_singleton.mp new
        exact reply.1

theorem walked (h : Provider.Prefix g policy (logging o) q args m a f ks n b) : Extends o a.2 b.2 := by
  induction h with
  | begin => exact refl
  | next _ go ih => exact together ih (changeLog go)

theorem ran (h : Provider.Execution g policy (logging o) f ks m a out n b) : Extends o a.2 b.2 := by
  induction h with
  | stop go => exact changeLog go
  | next go _ ih => exact together (changeLog go) ih

def Accepts (oracle : Provider.Oracle σ) (target : Provider.Oracle (σ × Log σ)) (log : Log σ) :=
  ∀ {leaf args m a out b}, logging oracle leaf args m a out b → b.2 <+: log → target leaf args m a out b

theorem supplies (ok : Offers u log) : Accepts o (logging u) log := by
  intro leaf args m a out b reply h
  refine ⟨?_,reply.2⟩
  apply ok ⟨⟨leaf,args,m,out⟩,a.1,b.1⟩
  apply h.subset
  simp [reply.2,contents]

private theorem adapt (provided : Accepts o v xs) (h : Provider.Step g policy (logging o) f ks m a next b) (incl : b.2 <+: xs) :
    Provider.Step g policy v f ks m a next b := by
  cases h with
  | ordinary go => exact .ordinary go
  | foreign call =>
    cases call with
    | dispatch f p q k s => exact .foreign (.dispatch f p q k (provided s incl))

theorem path (provided : Accepts o v xs) (h : Provider.Prefix g policy (logging o) q args m a f ks n b) (incl : b.2 <+: xs) :
    Provider.Prefix g policy v q args m a f ks n b := by
  induction h with
  | begin => exact .begin
  | next _ go ih => exact .next (ih ((changeLog go).earlier.trans incl)) (adapt provided go incl)

theorem execution (provided : Accepts o v xs) (h : Provider.Execution g policy (logging o) f ks m a out n b) (incl : b.2 <+: xs) :
    Provider.Execution g policy v f ks m a out n b := by
  induction h with
  | stop go => exact .stop (adapt provided go incl)
  | next go rest ih => exact .next (adapt provided go ((ran rest).earlier.trans incl)) (ih incl)

end Replay

end ViveProofs.Expressions.Behavior
