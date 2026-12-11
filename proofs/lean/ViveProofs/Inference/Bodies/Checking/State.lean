-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Anchors
import ViveProofs.Inference.Discovery.Reduction

/-! The discovery actions preserve the set of possible source
    anchors and the environment used to resolve each head. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot Agenda Discover)
open Discovery (Language language)

structure Inside (p : Ty → Prop) (lang : Language) (q : Data) : Prop where
  types : Within p q.forest
  language : Discovery.language q = lang

theorem Inside.same {q z : Data} (h : Inside p lang q) (forest : z.forest = q.forest)
    (eq : Discovery.language z = Discovery.language q) : Inside p lang z :=
  ⟨forest.symm ▸ h.types,eq.trans h.language⟩

def Keeps (p : Ty → Prop) (lang : Language) (m : Discover a α) :=
  ∀ q : Snapshot a, Inside p lang q → Inside p lang (m q).2

namespace Keeps

variable {p : Ty → Prop} {lang : Language} {old : Agenda → Prop}

theorem pure (x : α) : Keeps p lang (pure x : Discover old α) := fun _ h => h
theorem get : Keeps p lang (get : Discover old (Snapshot old)) := fun _ h => h

theorem bind {m : Discover old α} {f : α → Discover old β} (h : Keeps p lang m) (k : ∀ x, Keeps p lang (f x)) :
    Keeps p lang (m >>= f) := fun q init => k (m q).1 (m q).2 (h q init)

theorem discard {m : Discover old α} (h : Keeps p lang m) : Keeps p lang (discard m) := h

theorem sequence {f : α → Discover old Unit} {xs : List α} (k : ∀ x ∈ xs, Keeps p lang (f x)) :
    Keeps p lang (Traversal.sequence f xs) := by
  induction xs with
  | nil => exact pure ()
  | cons x xs ih => exact bind (k x (.head _)) fun _ => ih (fun x mem => k x (.tail _ mem))

theorem attach (i : Var) (j : Option Var) : Keeps p lang (PrivateInputs.attach (old := old) i j) := by
  intro q init
  cases j with
  | none => exact init
  | some v => exact ⟨init.types.learn i v,init.language⟩

theorem ask (v : Option Var) : Keeps p lang (Discovery.ask (old := old) v) := by
  intro q init
  cases v with
  | none => exact init
  | some i => exact ⟨init.types.find i,init.language⟩

theorem allocate (ty : Option Ty) (ok : ∀ t, ty = some t → p t) : Keeps p lang (PrivateInputs.allocate (old := old) ty) :=
  fun _ h => ⟨h.types.push ok,h.language⟩
theorem blank : Keeps p lang (PrivateInputs.allocate (old := old) none) := allocate none (by simp)
theorem fixed {t : Ty} (h : p t) : Keeps p lang (PrivateInputs.allocate (old := old) (some t)) := allocate (some t) (by simp [h])
theorem local_ (n v) : Keeps p lang (PrivateInputs.setLocal (old := old) n v) := fun _ h => ⟨h.types,h.language⟩

theorem annotation (ok : ∀ t, ann = some t → p (lang.calls.env.annotation t.text)) :
    Keeps p lang (PrivateInputs.annotate (old := old) ann) := by
  intro q init
  cases ann with
  | none => exact init
  | some t =>
    have ty : q.types = lang.calls.env := congrArg (fun l => l.calls.env) init.language
    have known : p (q.types.annotation t.text) := ty.symm ▸ ok t rfl
    exact fixed known q init

theorem scope {m : Discover old Unit} (h : Keeps p lang m) : Keeps p lang (PrivateInputs.scope m) := by
  intro q ok
  exact ⟨(h q ok).types,(h q ok).language⟩

end Keeps

end ViveProofs.Inference.Bodies.Checking
