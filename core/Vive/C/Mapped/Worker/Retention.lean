-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Execution

/-! Identify C cells that keep their entry value. Each label leaves
the cell alone and no nested call receives its address. This allows
several value parameters to originate in the same caller cell. -/
namespace Vive.C.Mapped.Body

def Block.keeps (i : Nat) : Block → Bool
  | .assign d .. | .get d .. => i != d
  | .call site => (site.referent i).isNone
  | _ => true

def constant (w : Function) (i : Nat) := w.blocks.all (·.2.keeps i)

def Same (w : Function) (before after_ : Cells) := ∀ i, constant w i → after_ i = before i

theorem Same.refl (w : Function) (s : Cells) : Same w s s := fun _ _ => rfl

theorem Same.trans (x : Same w a b) (y : Same w b c) : Same w a c :=
  fun i h => (y i h).trans (x i h)

private theorem preserved {w : Function} (hit : w.fetch label = some b) (fixed : constant w i) : b.keeps i := by
  obtain ⟨xs,ys,parts,_⟩ := List.lookup_eq_some_iff.mp hit
  exact List.all_eq_true.mp fixed (label,b) (by rw [parts]; simp)

private theorem write {s : Cells} (outside : i ≠ d) : put s d v i = s i := by simp [put,outside]

theorem unchanged {w : Function} {s : Cells} {b : Block} (hit : w.fetch label = some b)
    (move_ : b.execute m s w.vars = some pt) : Same w s pt.cells := by
  intro i fixed
  have h := preserved hit fixed
  cases b with
  | ret _ | call _ => contradiction
  | jump _ => cases move_; rfl
  | branch _ _ _ =>
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp move_
    cases done
    rfl
  | assign d e l =>
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp move_
    cases done
    exact write (bne_iff_ne.mp h)
  | get d src e idx y n =>
    obtain ⟨obj,got,more⟩ := Option.bind_eq_some.mp move_
    cases obj <;> try contradiction
    case sequence v =>
      obtain ⟨index,_,rest⟩ := Option.bind_eq_some.mp more
      change (if !(index < v.count) then some (Point.mk n s) else (e.load m v index).bind (fun x => some ⟨y,put s d x⟩)) = some pt at rest
      split at rest
      · cases rest; rfl
      · obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
        cases done
        exact write (bne_iff_ne.mp h)

theorem untouched {w : Function} {call : Invocation} (hit : w.fetch label = some (.call call)) (s after_ : Cells) :
    Same w s (call.restore s after_) := by
  intro i fixed
  have no : call.referent i = none := Option.isNone_iff_eq_none.mp (preserved hit fixed)
  simp [Invocation.restore,no]

end Vive.C.Mapped.Body
