-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Retention
import ViveProofs.Renderer.Effects.Writes
import ViveProofs.Renderer.Slots

namespace Vive.C.Mapped.Body

theorem recover_at (vs : Vars) (s : Cells) (i : Nat) : recover s (physical vs s) i = s i := by
  cases t : vs.type? i with
  | none => simp [recover,physical,t]
  | some ty =>
    cases ty <;> simp [recover,physical,t]
    all_goals cases e : s i with
    | none => rfl
    | some d => cases d <;> simp [payload,fixedPayload,ViveProofs.Renderer.intWord_nat,Core.IntRep.encode_decode64]

theorem recover_write (c : Cells) (s : Scalar.Store) (i : Nat) (ty : Scalar.CType) (n : Int) :
    recover c (Scalar.put s i ⟨ty,some n,true⟩) = put (recover c s) i (.word (Core.intWord n)) := by
  funext j
  by_cases eq : i = j
  · subst j; simp [recover,Scalar.put,put]
  · simp [recover,Scalar.put,put,eq,Ne.symm eq]

theorem recovered (vs : Vars) (s : Cells) : recover s (physical vs s) = s := funext (recover_at vs s)

variable {label : String}

theorem preserved {w : Function} (hit : w.fetch label = some b) (fixed : constant w i) : b.keeps w.vars i := by
  obtain ⟨xs,ys,parts,_⟩ := List.lookup_eq_some_iff.mp hit
  exact List.all_eq_true.mp fixed (label,b) (by rw [parts]; simp)

private theorem write {s : Cells} (outside : i ≠ d) : put s d v i = s i := by simp [put,outside]

private theorem outside (ns : List Nat) (xs : List Datum) (s : Cells) (h : i ∉ ns) :
    scatter s ns xs i = s i := by
  induction ns generalizing s xs with
  | nil => rfl
  | cons n ns ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.mem_cons,not_or] at h
      change scatter (put s n x) ns xs i = _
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

/-- One physical struct. When it is open the field cells hold its
components, in declared order. They have no separate C storage. -/
def ProductMove.frame (op : ProductMove) (active : Bool) (s : Cells) : Cells := fun i =>
  if i ∈ op.fields then none
  else if i = op.object ∧ active then (op.fields.mapM s).map Datum.product else s i

private theorem gathered (ids : List Nat) (xs : List Datum) (s : Cells)
    (fresh : ids.Nodup) (width : xs.length = ids.length) :
    ids.mapM (scatter s ids xs) = some xs := by
  induction ids generalizing xs s with
  | nil => cases xs <;> simp_all
  | cons i ids ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨other,nd⟩ := List.nodup_cons.mp fresh
      change (i :: ids).mapM (scatter (put s i x) ids xs) = _
      rw [List.mapM_cons, outside ids xs _ other, ih xs _ nd (Nat.succ.inj width)]
      simp [put]

/-- Changing representation at a jump preserves every physical cell. -/
theorem ProductMove.same_frame (op : ProductMove) (sep : (op.object :: op.fields).Nodup)
    (first : op.first = 0)
    (width : ∀ xs, op.pack = false → s op.object = some (.product xs) → xs.length = op.fields.length)
    (ran : op.run s = some c) : op.frame (!op.pack) c = op.frame op.pack s := by
  funext i
  by_cases shadow : i ∈ op.fields
  · simp [frame,shadow]
  by_cases root : i = op.object
  · subst i
    unfold run at ran
    cases dir : op.pack
    · simp only [dir,Bool.false_eq_true,↓reduceIte] at ran
      obtain ⟨data,at_,rest⟩ := Option.bind_eq_some.mp ran
      cases data <;> try contradiction
      next xs =>
        obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
        cases done
        simp [frame,shadow,first,at_,gathered op.fields xs s (List.nodup_cons.mp sep).2 (width xs dir at_)]
    · simp only [dir,↓reduceIte] at ran
      obtain ⟨xs,at_,done⟩ := Option.bind_eq_some.mp ran
      cases done
      simp [frame,shadow,put,at_]
  · simp only [frame,shadow,root,false_and,↓reduceIte]
    apply retained op _ ran
    cases dir : op.pack <;> simp [writes,dir,shadow,root]

theorem writes_keeps (xs : Updates) (stay : i ∉ xs.map Prod.fst) (ran : writes h vs s xs = some after_) :
    after_ i = s i := by
  induction xs generalizing s with
  | nil => cases ran; rfl
  | cons item xs ih =>
    cases item
    simp only [List.map_cons,List.mem_cons,not_or] at stay
    obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp ran
    exact (ih stay.2 more).trans (write stay.1)

theorem seed_keeps (stay : i ∉ destinations it) (ran : seed h vs s n it = some after_) : after_ i = s i := by
  cases it with
  | none => cases ran; rfl
  | some it =>
    simp only [destinations,List.mem_cons,List.mem_append,not_or] at stay
    obtain ⟨s',run_,done⟩ := Option.bind_eq_some.mp ran
    cases Option.some.inj done
    exact (write stay.1).trans ((writes_keeps _ stay.2.2.1 run_).trans (write stay.2.1))

theorem increment_keeps (stay : i ∉ destinations it) (ran : increment h vs s it = some after_) :
    after_ i = s i := by
  cases it with
  | none => cases ran; rfl
  | some it =>
    simp only [destinations,List.mem_cons,List.mem_append,not_or] at stay
    obtain ⟨s',run_,more⟩ := Option.bind_eq_some.mp ran
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj done
    exact (write stay.1).trans (writes_keeps _ stay.2.2.2 run_)

theorem branch_cells {b : Branch} (ran : b.run m s = some pt) : pt.cells = s := by
  obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp ran
  cases Option.some.inj done
  rfl

theorem region_keeps {r : Region} (stay : i ∉ destinations r.iteration)
    (ran : r.execute entry m s vs h = some pt) : pt.cells i = s i := by
  cases entry with
  | false =>
    obtain ⟨_,inc,done⟩ := Option.bind_eq_some.mp ran
    rw [branch_cells done,increment_keeps stay inc]
  | true =>
    obtain ⟨selected,_,more⟩ := Option.bind_eq_some.mp ran
    cases selected with
    | none => rw [branch_cells more]
    | some n =>
      obtain ⟨_,set,done⟩ := Option.bind_eq_some.mp more
      rw [branch_cells done,seed_keeps stay set]

theorem unchanged {w : Function} {s : Cells} {b : Block} (hit : w.fetch label = some b)
    (move_ : b.execute m s w.vars = some pt) : Same w s pt.cells := by
  intro i fixed
  have h := preserved hit fixed
  clear hit
  induction b with
  | guarded r cold hot ihCold ihHot =>
    obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp move_
    obtain ⟨cold_,hot_⟩ := Bool.and_eq_true_iff.mp h
    split at next
    · exact ihHot next hot_
    · exact ihCold next cold_
  | ordered r entry => exact region_keeps (of_decide_eq_true h) move_
  | owner _ | ret _ | call _ | negative _ => contradiction
  | jump _ => cases move_; rfl
  | branch _ _ _ =>
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp move_
    cases done
    rfl
  | extract src first ids next miss =>
    obtain ⟨obj,read_,more⟩ := Option.bind_eq_some.mp move_
    cases obj <;> try contradiction
    case tagged tag start values =>
      cases test : miss.filter (fun p => tag != p.1) with
      | some pair => simp [test] at more; cases more; rfl
      | none =>
        simp only [test] at more
        obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp more
        cases done
        exact outside ids values s (of_decide_eq_true h)
  | inject _ _ _ _ _ | assign _ _ _ =>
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
    have frozen := ViveProofs.Renderer.Effects.preserved (of_decide_eq_true h) ran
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
