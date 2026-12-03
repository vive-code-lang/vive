-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Demands
import Vive.Compiler.Optimization.OwnerDefaults.Safety

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

open Core
variable {g : Checked} {n : Nat} {p : Site} {w : Written} {o : Observed}

private def Bound (n : Nat) : Action → Prop
  | .read i _ | .write i _ => i < n
  | .pass _ => True

private theorem op_bound (hit : operation g n p op y z = some a) : Bound n a := by
  unfold operation Flow.operation at hit
  dsimp only at hit
  split at hit
  all_goals repeat' first
    | contradiction
    | solve | cases Option.some.inj hit; first | trivial | (dsimp only [Bound]; omega)
    | solve | obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp hit; trivial
    | split at hit

private theorem bound (hit : action g n p = some a) : Bound n a := by
  unfold action Flow.action at hit
  cases q : g.findProc? p.name with
  | none => rw [q] at hit; contradiction
  | some f =>
    rw [q] at hit
    simp only [Option.bind_eq_bind,Option.some_bind] at hit
    cases site : f.code[p.pc]? with
    | none => rw [site] at hit; contradiction
    | some ins =>
      simp only [site,Option.some_bind] at hit
      cases ins with
      | step _ _ _ => exact op_bound hit
      | jump _ => cases Option.some.inj hit; trivial
      | fault => contradiction
      | ret b =>
        cases h : Flow.resume p b <;> simp only [h,Option.none_bind,Option.some_bind] at hit
        · contradiction
        · cases Option.some.inj hit; trivial

def Fresh (ps : Pending) (i : Nat) (p : Site) := ∃ w, (p,w) ∈ ps ∧ ¬w.contains i
def Ready (ps : Pending) (n : Nat) := ∀ x ∈ ps, x.2.Normal n

structure Transfer (g : Checked) (n : Nat) (p : Site) (w : Written) (o o' : Observed) (next : Pending) : Prop where
  valid : WellFormed o' n
  ready : Ready next n
  remembered : ∀ i, Needed o i → Needed o' i
  flow : ∀ i, i < n → ¬ w.contains i → ¬ Needed o' i →
    ∃ a, action g n p = some a ∧ Action.Permits i (Fresh next i) a

private theorem full (good : WellFormed o n) (all : w.contiguous = n) :
    Transfer g n p w o o [] :=
  ⟨good,by simp [Ready],fun _ h => h,fun i inside fresh _ => (fresh ((w.has i).mpr (.inl (all.symm ▸ inside)))).elim⟩

private theorem exposure (good : WellFormed o n) (valid : w.Normal n) :
    Transfer g n p w o {o with escapes := some (o.escapes.elim w (·.meet w))} [] := by
  cases h : o.escapes with
  | none =>
    refine ⟨⟨good.1,?_⟩,by simp [Ready],?_,?_⟩
    · rintro _ eq; cases Option.some.inj eq; exact valid
    · rintro i (hit|⟨old,eq,_⟩)
      · exact .inl hit
      · rw [h] at eq; contradiction
    · exact fun i _ fresh skip => (skip (.inr ⟨w,rfl,fresh⟩)).elim
  | some last =>
    refine ⟨⟨good.1,?_⟩,by simp [Ready],?_,?_⟩
    · rintro _ eq; cases Option.some.inj eq; exact (good.2 last h).meet valid
    · rintro i (hit|⟨old,eq,unwritten⟩)
      · exact .inl hit
      · cases Option.some.inj (eq.symm.trans h)
        exact .inr ⟨_,rfl,fun hm => unwritten ((Written.meet_has _ _ _).mp hm).1⟩
    · intro i _ fresh skip
      exact (skip (.inr ⟨_,rfl,fun hm => fresh ((Written.meet_has _ _ _).mp hm).2⟩)).elim

private theorem passed (good : WellFormed o n) (valid : w.Normal n) (hit : action g n p = some (.pass xs)) :
    Transfer g n p w o o (xs.map (·,w)) := by
  refine ⟨good,?_,fun _ h => h,?_⟩
  · intro _ h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact valid
  · intro i _ fresh _
    exact ⟨_,hit,fun x h => ⟨w,List.mem_map.mpr ⟨x,h,rfl⟩,fresh⟩⟩

private theorem read (good : WellFormed o n) (valid : w.Normal n) (hit : action g n p = some (.read i q)) :
    Transfer g n p w o (if w.contains i then o else {o with reads := o.reads.insert i}) [(q,w)] := by
  have pending : Ready [(q,w)] n := by simpa [Ready] using valid
  split
  · rename_i covered
    exact ⟨good,pending,fun _ h => h,fun _ _ fresh _ =>
      ⟨_,hit,fun eq => fresh (eq.symm ▸ covered),w,List.mem_cons_self,fresh⟩⟩
  · refine ⟨⟨?_,good.2⟩,pending,?_,?_⟩
    · intro j h
      rcases Std.HashSet.mem_insert.mp h with eq|old
      · cases beq_iff_eq.mp eq; exact bound hit
      · exact good.1 _ old
    · rintro _ (got|escaped)
      · exact .inl (Std.HashSet.mem_insert.mpr (.inr got))
      · exact .inr escaped
    · intro j _ fresh skip
      exact ⟨_,hit,fun eq => skip (.inl (by simp [eq])),w,List.mem_cons_self,fresh⟩

private theorem write (good : WellFormed o n) (valid : w.Normal n) (hit : action g n p = some (.write i q)) :
    Transfer g n p w o o [(q,w.write i)] := by
  refine ⟨good,?_,fun _ h => h,?_⟩
  · simpa [Ready] using (valid.write (bound hit))
  · intro k _ fresh _
    exact ⟨_,hit,fun ne => ⟨_,List.mem_cons_self,fun mem => ((w.write_has i k).mp mem).elim fresh ne⟩⟩

theorem transfer (good : WellFormed o n) (valid : w.Normal n)
    (ran : expand g.findProc? n p w o = some (o',xs)) : Transfer g n p w o o' xs := by
  unfold expand at ran
  split at ran
  · rename_i complete
    cases Option.some.inj ran
    exact full good (beq_iff_eq.mp complete)
  split at ran
  · dsimp only at ran
    split at ran <;> try contradiction
    cases Option.some.inj ran
    exact exposure good valid
  · cases Option.some.inj ran; exact passed good valid (by assumption)
  · cases Option.some.inj ran; exact read good valid (by assumption)
  · cases Option.some.inj ran; exact write good valid (by assumption)

end Vive.Compiler.Optimization.OwnerDefaults.Producer
