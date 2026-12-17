-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Script

namespace Vive.C.Objects
/-- A symbolic script for the scalar actions of a composite layout.
    This computation takes time proportional to the declaration tree,
    even when a fixed array has a large extent. -/
def Body.template (emit : Atom → List α) (shape : Body) (level := 0) (p : Position := .root) : Script α :=
  match shape with
  | .scalar a => .at_ p (emit a)
  | .loop n stride child =>
    if n = 1 then child.template emit level p
    else .repeat_ n (child.template emit (level+1) (.item p level stride))
  | .fields fs => .many fs.attach fun x => x.val.1.template emit level (.member p x.val.2)
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · simp; omega
  · exact Body.small (k := x.val.2) x.property

def events (emit : Atom → List α) (a : Access) := (emit a.atom).map (a.offset,·)

/-- Expanding the typed script gives the precise scalar events, in
    order, at the byte addresses calculated by the loop indices. -/
theorem Body.expansion (shape : Body) (emit : Atom → List α) (env : List Nat) (p : Position)
    (scope : p.depth ≤ env.length) :
    (shape.template emit env.length p).run env = (shape.accesses (p.eval env)).flatMap (events emit) := by
  cases shape with
  | scalar a => rw [template,Script.run_at,accesses]; simp [events]
  | loop n stride elem =>
    rw [template,expand (b := .loop n stride elem) rfl,children,List.flatMap_assoc,List.flatMap_map]
    by_cases single : n = 1
    · subst n
      simpa [List.range_succ,Position.eval] using expansion elem emit env p scope
    rw [if_neg single,Script.run_repeat]
    apply congrArg (List.flatMap · (List.range n))
    funext i
    let q := Position.item p env.length stride
    have bound : q.depth ≤ (env ++ [i]).length := by simp [q,Position.depth]; omega
    have eq : q.eval (env ++ [i]) = p.eval env + i*stride := by
      simp [q,Position.eval,p.stable scope]
    simpa [eq] using expansion elem emit (env ++ [i]) q bound
  | fields fs =>
    rw [template,Script.run_many,accesses.eq_def]
    dsimp only [children]
    rw [List.flatMap_assoc]
    apply congrArg (List.flatMap · fs.attach)
    funext x
    exact expansion x.val.1 emit env (.member p x.val.2) scope
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · simp; omega
  · exact Body.small (k := x.val.2) x.property

theorem Body.expanded (shape : Body) (emit : Atom → List α) :
    (shape.template emit).run [] = (shape.accesses 0).flatMap (events emit) :=
  shape.expansion emit [] .root (Nat.le_refl 0)

end Vive.C.Objects
