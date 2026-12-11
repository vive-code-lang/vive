-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Fields
import Vive.Core.Check.Resolve.References

namespace Vive.Core.Check.OperandScope
open Result
variable {g : Typing.Env} {d : OperandScope}

theorem property (hi : i < g.slots.size) (hd : j < g.slots.size) (dst : g.ty j = .word)
    (pick : storageProperty (g.ty i) name = some use) : Typing.HasOperands g (use j i) := by
  unfold storageProperty at pick
  split at pick <;> try contradiction
  all_goals cases Option.some.inj pick
  all_goals apply operands
  all_goals try simp_all [Typing.Shape]
  all_goals repeat' first | assumption | rfl | constructor

theorem widthOfBytes (dest : g.ty i = .word) (bytes : (g.ty j).isByteView) : Typing.Shape g (.len i j) := by
  refine ⟨dest,?_⟩
  cases eq : g.ty j <;> rw [eq] at bytes <;> first | rfl | contradiction

theorem widthOfArray (dest : g.ty i = .word) (arr : (g.ty j).referent = .array n t) : Typing.Shape g (.len i j) := by
  refine ⟨dest,?_⟩
  cases eq : g.ty j <;> rw [eq] at arr <;> try contradiction
  all_goals cases arr <;> rfl

theorem access (dst : g.ty i = .ref t) (out : g.project j q = some t) : Typing.Shape g (.borrow i j q) := by
  simp [Typing.Shape,out,dst]

theorem dereference (src : i < g.slots.size) (ty : g.ty i = .ref t) : g.project i ⟨true,[]⟩ = some t := by
  rw [indirect src ty]; rfl

theorem member (src : i < g.slots.size) (ty : g.ty i = .ref t) (next_ : g.projectField t j = some x) :
    g.project i ⟨true,[j]⟩ = some x := by
  simp [indirect src ty,next_]

theorem duplicate (src : j < g.slots.size) (out : g.ty j = .ref t ∨ g.ty j = t) :
    g.project j ⟨g.ty j == .ref t,[]⟩ = some t := by
  by_cases eq : g.ty j = .ref t
  · rw [beq_iff_eq.mpr eq]; exact dereference src eq
  rw [beq_eq_false_iff_ne.mpr eq,direct src,out.resolve_left eq]

theorem Matched.route (m : Matched d g) (lookup : SameLookup rs g.records) (origin : d.decl.layoutSite = g.caller.layoutSite) :
    Ensures (fun (path,t) => i < g.slots.size → g.project i path = some t)
      (FieldProjection.resolve rs d.decl.layoutSite (d.slot i).ty names) := by
  rw [m.ty]
  unfold Ensures
  rintro ⟨q,t⟩ hit hi
  have check_ := projected (names := names) lookup origin hi
  unfold Ensures at check_
  exact check_ _ hit

end Vive.Core.Check.OperandScope
