-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Invocation
import Vive.Core.IR.Program

/-!
# Routing a numerical invocation through a C parameter list

The layout records the actual parameters of both calls, their
logical slots, and the allocation of the caller's variables.
Each source argument corresponds to the right C operand and
carrier. A value parameter must be live and retained. The caller
supplies its proof of retention for ordinary children, while a
numeric provider preserves all live inputs on both exits.
-/

namespace Vive.Core.Native.FloatingC.Wiring

open C.Scalar (Variable Invocation Address)

structure Layout where
  vars : List Variable
  addr : Address
  args : List Nat
  site : Invocation
  params : List Variable
  decl : Proc

namespace Layout
variable (w : Layout)

abbrev Binding (kept : Nat → Prop) (j : Nat) (parent child : Variable) (s : Slot) :=
  parent.ty = child.ty ∧ w.site.args[j]? = some ⟨parent.place,child.pointer⟩ ∧
  (child.pointer = false → s.live ∧ kept j) ∧
  w.site.referent w.addr (w.addr parent.place) = if child.pointer then some j else none

def Route (kept : Nat → Prop) (i j : Nat) :=
  match w.vars[i]?,w.params[j]?,w.decl.args[j]? with
  | some src,some dst,some slot => w.Binding kept j src dst slot
  | _,_,_ => False

instance [DecidablePred kept] : Decidable (w.Route kept i j) := by unfold Route; split <;> infer_instance

abbrev Connected (kept : Nat → Prop) :=
  w.site.separate w.addr ∧ w.args.length = w.params.length ∧ w.site.args.length = w.args.length ∧
  ∀ pair ∈ w.args.zipIdx, w.Route kept pair.1 pair.2

abbrev Indexed := ∀ (i : Nat) v, w.vars[i]? = some v → w.addr v.place = i

structure Link (kept : Nat → Prop) (i j : Nat) where
  parent : Variable
  child : Variable
  slot : Slot
  from_ : w.vars[i]? = some parent
  into : w.params[j]? = some child
  decl : w.decl.args[j]? = some slot
  valid : w.Binding kept j parent child slot

variable {w}

theorem link (h : w.Route kept i j) : Nonempty (w.Link kept i j) := by
  unfold Route at h
  split at h
  · exact ⟨⟨_,_,_,by assumption,by assumption,by assumption,h⟩⟩
  · contradiction

theorem route (h : w.Connected kept) (pos : w.args[j]? = some i) : Nonempty (w.Link kept i j) :=
  link (h.2.2.2 (i,j) (List.mem_zipIdx_iff_getElem?.mpr pos))

theorem route_at (h : w.Connected kept) (inside : j < w.params.length) :
    ∃ i, w.args[j]? = some i ∧ Nonempty (w.Link kept i j) := by
  have pos := getElem?_pos w.args j (h.2.1.symm ▸ inside)
  exact ⟨_,pos,route h pos⟩

theorem Link.referent (path : w.Link kept i j) (idx : w.Indexed) :
    w.site.referent w.addr i = if path.child.pointer then some j else none := by
  simpa only [idx _ _ path.from_] using path.valid.2.2.2

theorem separate (h : w.Connected kept) (idx : w.Indexed) (apart : i ∉ w.args) :
    w.site.referent w.addr i = none := by
  cases hit : w.site.referent w.addr i with
  | none => rfl
  | some j =>
    obtain ⟨within,pred,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    have v := getElem?_pos w.site.args j within
    rw [h.2.2.1,h.2.1] at within
    obtain ⟨k,pos,⟨path⟩⟩ := route_at h within
    have arg := Option.some.inj (v.symm.trans path.valid.2.1)
    simp only [arg,idx _ _ path.from_,Bool.and_eq_true,beq_iff_eq] at pred
    exact (apart (pred.2 ▸ List.mem_of_getElem? pos)).elim

end Layout

end Vive.Core.Native.FloatingC.Wiring
