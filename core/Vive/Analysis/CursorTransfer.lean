import Vive.Analysis.CursorQuery
import Vive.Analysis.CursorStep

namespace Vive.Analysis.Cursor

open System

private def forget (rule : Rule) (dst : Nat) (a b : Term) : Query Order :=
  if a.uses dst || b.uses dst then .const .unknown else rule a b

private theorem forget_sound (h : Sound rule facts x) (same : Others dst x y) : Sound (forget rule dst) facts y := by
  intro a b
  simp only [forget]
  split
  · trivial
  · rename_i kept
    have ⟨ha,hb⟩ : a.uses dst = false ∧ b.uses dst = false := by simpa using kept
    rw [value_other same ha, value_other same hb]
    exact h a b

private def substitute (dst : Nat) (source : Arg) (t : Term) : Option Term :=
  if t = .word (.reg dst) then some (.word source) else if t.uses dst then none else some t

private theorem substitute_value {t u : Term} (same : Others d x y) (written : value y (.reg d) = value x s)
    (found : substitute d s t = some u) : t.val y = u.val x := by
  unfold substitute at found
  split at found
  · rename_i target
    subst t
    cases found
    exact congrArg UInt64.toNat written
  · split at found
    · contradiction
    · cases found
      exact value_other same (Bool.eq_false_iff.mpr (by assumption))

private def assign (rule : Rule) (d : Nat) (s : Arg) (a b : Term) : Query Order :=
  match substitute d s a, substitute d s b with
  | some l, some r => rule l r
  | _, _ => .const .unknown

private theorem assign_sound (h : Sound rule facts x) (same : Others d x y)
    (written : value y (.reg d) = value x s) : Sound (assign rule d s) facts y := by
  intro a b
  cases ha : substitute d s a <;> cases hb : substitute d s b <;> simp [assign,ha,hb,Order.holds,Query.run]
  rw [substitute_value same written ha, substitute_value same written hb]
  exact h _ _

private def stronger (q : Query Order) := q.map (· == .strict)
private def whenTrue (q : Query Bool) (o : Order) := q.map (fun test => if test then o else .unknown)

private def room (terms : Array Term) (rule : Rule) (src : Arg) : Query Bool :=
  Query.any terms.toList fun t => match t with
    | .word _ => stronger (rule (.word src) t)
    | .size _ => .const false

private theorem room_sound (h : Sound rule facts x) (found : (room terms rule src).run facts = true) :
    (value x src).toNat + 1 < UInt64.size := by
  simp only [room, Query.run_any] at found
  obtain ⟨t,_,strict⟩ := List.any_eq_true.mp found
  cases t with
  | size => contradiction
  | word w =>
    have order := h (.word src) (.word w)
    have r : (rule (.word src) (.word w)).run facts = .strict := by simpa [stronger] using strict
    rw [r] at order
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt order) (value x w).toNat_lt_size

/-- A wrapping increment is always at most its mathematical successor. A
    strict lower bound on the new word needs evidence that it did not wrap. -/
private def increment (rule : Rule) (nonwrap : Query Bool) (dst : Nat) (src : Arg) (a b : Term) : Query Order :=
  if a = .word (.reg dst) then
    if b.uses dst then .const .unknown else whenTrue (stronger (rule (.word src) b)) .weak
  else if b = .word (.reg dst) then
    if a.uses dst then .const .unknown else whenTrue (nonwrap.and ((rule a (.word src)).map Order.known)) .strict
  else forget rule dst a b

private theorem increment_sound (h : Sound rule facts x) (same : Others d x y)
    (written : value y (.reg d) = value x src + 1)
    (fits : nonwrap.run facts = true → (value x src).toNat + 1 < UInt64.size) :
    Sound (increment rule nonwrap d src) facts y := by
  intro a b
  simp only [increment]
  split
  · rename_i dest
    subst a
    split
    · trivial
    · rename_i untouched
      have hb := Bool.eq_false_iff.mpr untouched
      simp only [whenTrue, stronger, Query.run_map]
      split
      · rename_i selected
        have order := h (.word src) b
        rw [beq_iff_eq.mp selected] at order
        change (value y (.reg d)).toNat ≤ b.val y
        rw [written, value_other same hb, UInt64.toNat_add]
        exact Nat.le_trans (Nat.mod_le ..) (Nat.succ_le_of_lt order)
      · trivial
  · split
    · rename_i dest
      subst b
      split
      · trivial
      · rename_i untouched
        have ha := Bool.eq_false_iff.mpr untouched
        simp only [whenTrue, Query.run_map, Query.run_and]
        split
        · rename_i selected
          obtain ⟨nowrap,rel⟩ := Bool.and_eq_true_iff.mp selected
          have order := Order.le_of_known (h a (.word src)) rel
          change a.val y < (value y (.reg d)).toNat
          rw [written, value_other same ha, UInt64.toNat_add]
          change a.val x < ((value x src).toNat + 1) % UInt64.size
          rw [Nat.mod_eq_of_lt (fits nowrap)]
          exact Nat.lt_succ_of_le order
        · trivial
    · exact forget_sound h same a b

private def tested (cmp : Cmp) (ok reverse : Bool) (old : Order) : Order :=
  match cmp, ok, reverse with
  | .eq, true, _ => .weak
  | .eq, false, _ => if old.known then .strict else .unknown
  | .lt, true, false | .le, false, true => .strict
  | .lt, false, true | .le, true, false => .weak
  | _, _, _ => .unknown

private theorem tested_sound {cmp : Cmp} {a b : Word} {old : Order}
    (taken : cmp.eval a b = ok) :
    ∀ rev, old.holds (if rev then b.toNat else a.toNat) (if rev then a.toNat else b.toNat) →
      (tested cmp ok rev old).holds (if rev then b.toNat else a.toNat) (if rev then a.toNat else b.toNat) := by
  cases cmp <;> cases ok <;> intro rev <;> cases rev <;> cases old <;>
    simp_all [Vive.Core.IR.Cmp.eval, tested, Order.known, Order.holds, UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] <;> omega

private def compare (rule : Rule) (c : Cmp) (ok : Bool) (lhs rhs : Arg) (a b : Term) : Query Order :=
  let old := rule a b
  if a = .word lhs ∧ b = .word rhs then old.map fun o => o.best (tested c ok false o)
  else if a = .word rhs ∧ b = .word lhs then old.map fun o => o.best (tested c ok true o)
  else old

private theorem compare_sound (h : Sound rule facts x) (taken : c.eval (value x lhs) (value x rhs) = ok) :
    Sound (compare rule c ok lhs rhs) facts x := by
  intro a b
  simp only [compare]
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    rw [Query.run_map]
    exact Order.best_sound (h ..) (tested_sound taken false (h ..))
  · split
    · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
      rw [Query.run_map]
      exact Order.best_sound (h ..) (tested_sound taken true (h ..))
    · exact h a b

private def hit (old : Rule) (slot : Nat) (idx : Arg) (a b : Term) : Query Order :=
  if a = .word idx ∧ b = .size slot then .const .strict else old a b

private theorem hit_sound (h : Sound old facts y)
    (bound : (Term.word idx).val y < (Term.size slot).val y) : Sound (hit old slot idx) facts y := by
  intro a b
  simp only [hit]
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    exact bound
  · exact h a b

private def derive (terms : Array Term) (rule : Rule) (a b : Term) : Query Order :=
  let direct := rule a b
  match b with
  | .size _ =>
    let below := Query.any terms.toList fun mid =>
      ((rule a mid).map Order.known).and (stronger (rule mid b))
    direct.best (whenTrue below .strict)
  | .word _ =>
    if a = .word (.lit 1) then direct.best (whenTrue (stronger (rule (.word (.lit 0)) b)) .weak) else direct

private theorem derive_sound (h : Sound rule facts x) : Sound (derive terms rule) facts x := by
  intro a b
  cases b with
  | size s =>
    simp only [derive, Query.run_best, whenTrue, stronger, Query.run_map, Query.run_any]
    apply Order.best_sound (h a _)
    split
    · obtain ⟨m,_,both⟩ := List.any_eq_true.mp ‹_ = true›
      simp only [Query.run_and, Query.run_map] at both
      obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp both
      have above := h m (.size s)
      rw [beq_iff_eq.mp high] at above
      exact Nat.lt_of_le_of_lt (Order.le_of_known (h a m) low) above
    · trivial
  | word w =>
    simp only [derive]
    split
    · rename_i one
      subst a
      simp only [Query.run_best, whenTrue, stronger, Query.run_map]
      apply Order.best_sound (h ..)
      split
      · rename_i strong
        have positive := h (.word (.lit 0)) (.word w)
        rw [beq_iff_eq.mp strong] at positive
        exact Nat.succ_le_of_lt positive
      · trivial
    · exact h a _

/-- Precompute the queries shared by all visits to an instruction. An
    unchanged table is passed through without visiting the tracked keys. -/
inductive Action where
  | keep | clear | update (localRules : Kernel) (deriveBounds : Bool)

def Action.eval (closure : Kernel) (f : Facts) : Action → Facts
  | .keep => f
  | .clear => #[]
  | .update k deriveBounds =>
    let next := k.eval f
    if deriveBounds then closure.eval next else next

def closure (d : Domain) : Kernel := d.compile (derive d.terms d.reader)

private theorem closed_sound (h : Valid d f x) : Valid d ((closure d).eval f) x :=
  d.compile_sound (derive_sound (d.reader_sound h))

private def touches (d : Domain) (dst : Nat) : Bool :=
  d.keys.any fun (a,b) => a.uses dst || b.uses dst

private theorem kept_sound (h : Valid d f x) (same : Others dst x y) (silent : touches d dst = false) :
    Valid d f y := by
  intro j a b o hk cell
  have notTouched : (a.uses dst || b.uses dst) = false := by
    cases hit : (a.uses dst || b.uses dst)
    · rfl
    · have anyHit : touches d dst = true := Array.any_eq_true'.mpr ⟨(a,b), Array.mem_of_getElem? hk, hit⟩
      rw [silent] at anyHit; contradiction
  obtain ⟨ha,hb⟩ := Bool.or_eq_false_iff.mp notTouched
  rw [value_other same ha, value_other same hb]
  exact h hk cell

private def Term.retained (writes : List Nat) : Term → Bool
  | .word a => CallEffects.keeps writes a
  | .size s => !writes.contains s

private theorem retained_val {t : Term} (same : CallEffects.Preserves writes x y) (h : t.retained writes) :
    t.val y = t.val x := by
  cases t with
  | word a => simp [Term.val, value, same.arg h]
  | size s =>
    have kept : s ∉ writes := by simpa [Term.retained, List.contains_iff_mem] using h
    simp [Term.val, extent, same.row s kept]

private def retain (rule : Rule) (writes : List Nat) (a b : Term) : Query Order :=
  if a.retained writes && b.retained writes then rule a b else .const .unknown

private theorem retain_sound (h : Sound rule facts x) (same : CallEffects.Preserves writes x y) :
    Sound (retain rule writes) facts y := by
  intro a b
  unfold retain
  split
  · rename_i both
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp both
    rw [retained_val same ha, retained_val same hb]
    exact h a b
  · trivial

def lower (d : Domain) : Change → Action
  | .forgetAll => .clear
  | .keep => .keep
  | .frame writes => .update (d.compile (retain d.reader writes)) false
  | .write dst => if touches d dst then .update (d.compile (forget d.reader dst)) false else .keep
  | .assign dst a => if touches d dst then .update (d.compile (assign d.reader dst a)) true else .keep
  | .increment dst a => if touches d dst then
      .update (d.compile (increment d.reader (room d.terms d.reader a) dst a)) true else .keep
  | .compare c a b ok => if d.terms.contains (.word a) && d.terms.contains (.word b) then
      .update (d.compile (compare d.reader c ok a b)) true else .keep
  | .access dst s i => .update (d.compile (hit (forget d.reader dst) s i)) true
  | .store s i => .update (d.compile (hit d.reader s i)) true

theorem lower_sound {c : Change} (valid : Valid d f x) (step : c.permits x y) :
    Valid d ((lower d c).eval (closure d) f) y := by
  cases c with
  | forgetAll => intro j a b o _ empty; change (#[] : Facts)[j]? = some o at empty; simp at empty
  | keep => exact step ▸ valid
  | frame writes => exact d.compile_sound (retain_sound (d.reader_sound valid) step)
  | write dst =>
    simp only [lower]; split
    · exact d.compile_sound (forget_sound (d.reader_sound valid) step)
    · exact kept_sound valid step (Bool.eq_false_iff.mpr (by assumption))
  | assign dst s =>
    simp only [lower]; split
    · exact closed_sound (d.compile_sound (assign_sound (d.reader_sound valid) step.1 step.2))
    · exact kept_sound valid step.1 (Bool.eq_false_iff.mpr (by assumption))
  | increment dst s =>
    simp only [lower]; split
    · exact closed_sound (d.compile_sound (increment_sound (d.reader_sound valid) step.1 step.2
        (room_sound (d.reader_sound valid))))
    · exact kept_sound valid step.1 (Bool.eq_false_iff.mpr (by assumption))
  | compare c a b ok =>
    simp only [lower]; split
    · exact step.1 ▸ closed_sound (d.compile_sound (compare_sound (d.reader_sound valid) step.2))
    · exact step.1 ▸ valid
  | access dst s i => exact closed_sound (d.compile_sound (hit_sound (forget_sound (d.reader_sound valid) step.1) step.2))
  | store s i =>
    have kept : Sound d.reader f y := by
      intro a b
      rw [step.1 a, step.1 b]
      exact d.reader_sound valid a b
    change Valid d ((closure d).eval ((d.compile (hit d.reader s i)).eval f)) y
    apply closed_sound
    exact d.compile_sound (hit_sound kept step.2)

end Vive.Analysis.Cursor
