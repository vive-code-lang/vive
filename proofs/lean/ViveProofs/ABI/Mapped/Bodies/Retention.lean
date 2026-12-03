-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Retention
import ViveProofs.Renderer.Peeling.Writes
import ViveProofs.Renderer.Slots

namespace Vive.C.Mapped.Body

theorem recover_at (vs : Vars) (s : Cells) (i : Nat) : recover s (physical vs s) i = s i := by
  cases t : vs.type? i with
  | none => simp [recover,physical,t]
  | some ty =>
    cases ty <;> simp [recover,physical,t]
    cases e : s i with
    | none => rfl
    | some d => cases d <;> simp [payload,ViveProofs.Renderer.intWord_nat]

theorem recovered (vs : Vars) (s : Cells) : recover s (physical vs s) = s := funext (recover_at vs s)

variable {label : String}

private theorem preserved {w : Function} (hit : w.fetch label = some b) (fixed : constant w i) : b.keeps w.vars i := by
  obtain ⟨xs,ys,parts,_⟩ := List.lookup_eq_some_iff.mp hit
  exact List.all_eq_true.mp fixed (label,b) (by rw [parts]; simp)

private theorem write {s : Cells} (outside : i ≠ d) : put s d v i = s i := by simp [put,outside]

private theorem outside (ns : List Nat) (xs : List UInt64) (s : Cells) (h : i ∉ ns) :
    scatter s ns xs i = s i := by
  induction ns generalizing s xs with
  | nil => rfl
  | cons n ns ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.mem_cons,not_or] at h
      change scatter (put s n (.word x)) ns xs i = _
      rw [ih xs _ h.2,write h.1]

private theorem retained (op : ProductMove) (h : i ∉ op.writes) (ran : op.run s = some c) : c i = s i := by
  unfold ProductMove.run at ran
  cases mode : op.pack
  · simp only [mode,Bool.false_eq_true,↓reduceIte] at ran
    obtain ⟨data,_,rest⟩ := Option.bind_eq_some.mp ran
    cases data <;> try contradiction
    case product =>
      obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
      cases done
      exact outside _ _ s (by simpa [ProductMove.writes,mode] using h)
  · simp only [mode,↓reduceIte] at ran
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp ran
    cases done
    exact write (by simpa [ProductMove.writes,mode] using h)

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
  | product op next =>
    obtain ⟨_,ran,done⟩ := Option.bind_eq_some.mp move_
    cases done
    exact retained op (of_decide_eq_true h) ran
  | fragment f =>
    obtain ⟨result,ran,done⟩ := Option.bind_eq_some.mp move_
    cases done
    have frozen := ViveProofs.Renderer.Peeling.preserved (of_decide_eq_true h) ran
    change recover s result.store i = s i
    unfold recover
    rw [frozen]
    exact recover_at w.vars s i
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
