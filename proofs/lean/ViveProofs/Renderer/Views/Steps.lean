-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Effects

/-! Relate a Reference effect to the continuation, local values, and
    shared allocation contents of a parsed C statement. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars Block)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots}

def PossiblyWritten (m after : Memory) := Interleaving.Confined (fun _ _ => True) m after

def Follows (b : Block) (vars : Vars) (m : Memory) (c : C.Views.Slots) (yes no : Nat) (effect : Effect) (homes : Locations := none) :=
  ∃ out, b.eval vars c m.regions =
    some (.running ⟨C.label (if effect.ok then yes else no),out,effect.mem.regions⟩) ∧
    Storage vars.length effect.mem effect.slots out homes ∧ Effects vars c out m effect.mem

theorem assignedWithin (h : Storage vars.length m s c homes) (dst : C.Views.number? vars target = some i)
    (ok : C.Views.Fits vars i x)
    (value : C.Views.value (C.Views.lookup vars c) expr = some x) :
    Follows (.assign target expr (C.label yes)) vars m c yes no ⟨true,s.set! i (some (.word x)),m⟩ homes := by
  refine ⟨_,?_,h.updated (number_bound dst) .word,.assign _ _⟩
  simp [Block.eval,value,h.boundedTarget dst ok]

theorem assigned (h : Storage vars.length m s c homes) (dst : C.Views.word? vars target = some i)
    (value : C.Views.value (C.Views.lookup vars c) expr = some x) :
    Follows (.assign target expr (C.label yes)) vars m c yes no ⟨true,s.set! i (some (.word x)),m⟩ homes :=
  assignedWithin h (wide dst).1 (by simp [C.Views.Fits,(wide dst).2]) value

theorem assignments (h : Storage vars.length m s c homes) [Named homes vars] (source : ViewC.assignments vars target expr op)
    (ran : runOp policy s m op = .ok effect) :
    Follows (.assign target expr (C.label yes)) vars m c yes no effect homes := by
  unfold ViewC.assignments at source
  split at source
  · obtain ⟨_,read,e⟩ := Result.bind_ok ran
    cases e
    exact assigned h source.1 (integer (h.arg read source.2))
  · obtain ⟨_,left,rest⟩ := Result.bind_ok ran
    obtain ⟨_,right,e⟩ := Result.bind_ok rest
    cases e
    exact assigned h source.1 (integer (h.binary source.2 left right))
  · obtain ⟨_,read,e⟩ := Result.bind_ok ran
    cases e
    exact assigned h source.1 (integer (h.extent read source.2))
  · contradiction

theorem branch (h : Storage vars.length m s c homes) [Named homes vars] (source : ViewC.binary vars (some (ViewC.compare f)) a b expr)
    (ran : runOp policy s m (.cmp f a b) = .ok effect) :
    Follows (.branch expr (C.label yes) (C.label no)) vars m c yes no effect homes := by
  obtain ⟨x,left,rest⟩ := Result.bind_ok ran
  obtain ⟨y,right,e⟩ := Result.bind_ok rest
  cases e
  refine ⟨_,?_,h,.refl⟩
  simp [Block.eval,h.cmp source left right]
  cases f.eval x y <;> rfl

theorem cleared (h : Storage vars.length m s c homes) (i : Nat) :
    Follows (.jump (C.label yes)) vars m c yes no ⟨true,s.set! i none,m⟩ homes :=
  ⟨c,rfl,h.clear i,.refl⟩

end ViveProofs.Renderer.Views
