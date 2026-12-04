-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Projection.Storage
import Vive.Compiler.Optimization.State
import Vive.Core.Reference.Typing.Arguments

/-! Every formal position remains exact at return. The caller’s
    restoration and public observation use that common prefix,
    including vacant slots on the selected exit. -/
namespace ViveProofs.Renderer.Views.Projection
open Vive Core Native Reference
open C.Views (Vars)
open ViewC.Projection
open WordDemand (narrow project projectCell stored)
variable {s : Reference.Slots} {c : C.Views.Slots} {m : Memory} {vars : Vars}

structure Shared (n : Nat) (m : Memory) (s : Reference.Slots) (c : C.Views.Slots) : Prop where
  left : n ≤ s.size
  right : n ≤ c.size
  has : ∀ {i : Nat} {x}, i < n → s[i]? = some (some x) → ∃ y, c[i]? = some (some y) ∧ Holds m x y

theorem fromResident (st : Resident n vars m s c) (le : n ≤ vars.length) : Shared n m s c :=
  ⟨Nat.le_trans le st.covers,Nat.le_trans le st.physical,fun pos read => st.has read (.inl pos)⟩

variable {w : C.Views.Worker} (wide : ∀ v ∈ w.params, v.word32 = false)
include wide

theorem shared (out : ExitStore w m s c) : Shared w.params.length m s c := by
  have st := fromResident out (by simp [C.Scalar.Worker.vars])
  refine ⟨by simpa using st.left,st.right,?_⟩
  intro i v h hit
  exact st.has h ((parameter wide i h).trans hit)

omit wide

structure Published (w : C.Views.Worker) (m : Memory) (s : Reference.Slots) (c : C.Views.Slots) : Prop where
  extent : w.vars.length ≤ c.size
  prefix_ : Shared w.params.length m s c

theorem Published.replace (h : Published w m s c) {out : C.Views.Slots} (length : out.size = c.size)
    (equal : ∀ (i : Nat), i < w.params.length → out[i]? = c[i]?) : Published w m s out := by
  refine ⟨by rw [length]; exact h.extent,h.prefix_.left,by rw [length]; exact h.prefix_.right,?_⟩
  intro i v bound read
  rw [equal i bound]
  exact h.prefix_.has bound read

def formals (w : C.Views.Worker) (s : Reference.Slots) :=
  Array.ofFn (n := w.vars.length) fun i => if i.val < w.params.length then s[i.val]! else none

theorem valueAt (i : Nat) (bound : i < w.params.length) :
    (formals w s)[i]! = s[i]! := by
  have within : i < (formals w s).size := by simp [formals,C.Scalar.Worker.vars]; omega
  rw [getElem!_pos (formals w s) i within]
  simp [formals,bound]

theorem Published.resident (h : Published w m s c) : FrameStore w m (formals w s) c := by
  refine ⟨by simp [Extent,formals],h.extent,?_⟩
  intro i v hit _
  have bound : i < w.vars.length := by simpa [formals] using (Array.getElem?_eq_some_iff.mp hit).1
  simp [formals,bound] at hit
  by_cases arg : i < w.params.length
  · have lt := Nat.lt_of_lt_of_le arg h.prefix_.left
    apply h.prefix_.has arg
    simpa [arg,getElem?_pos s i lt,getElem!_pos s i lt] using hit
  · simp [arg] at hit

theorem outputs {d : Proc} (len : d.args.length = w.params.length) (given : Typed.Parameters types d live s) :
    Typed.Parameters types d live (formals w s) := by
  intro i a hit
  rw [valueAt i (len ▸ (List.getElem?_eq_some_iff.mp hit).1)]
  exact given i a hit

theorem observation {n : Nat} (len : n = w.params.length) :
    Compiler.Optimization.observed n (.returned ok (formals w s)) = Compiler.Optimization.observed n (.returned ok s) := by
  unfold Compiler.Optimization.observed
  have eq : (List.range n).map (fun i => (formals w s)[i]!) = (List.range n).map (fun i => s[i]!) := by
    apply List.map_congr_left
    exact fun i hi => valueAt i (len ▸ List.mem_range.mp hi)
  simp only [eq]

end ViveProofs.Renderer.Views.Projection
