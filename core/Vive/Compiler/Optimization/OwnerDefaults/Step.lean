-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Frames

/-! Lockstep execution of the Reference machine with a patch at
    a reviewed allocation. Each step agrees on memory and diagnostics. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference Machine ParallelReturn

variable {p : Site} {d : Patch} {q : CheckedProc} {g : Checked}

theorem returning (fits : Fits g p.stack ks) (resume_ : resume p b = some dest) (safe : d.SafeAt g dest) :
    ∃ k rest, ks = k :: rest ∧ Aligned g (k.resume b s) rest (k.resume b (d.slots p.owner s)) rest := by
  rcases p with ⟨name,pc,i,cs⟩
  cases fits with
  | root => contradiction
  | @call parent tail rest args y n f ps selected fits =>
    simp only [resume,Initialization.Flow.resume] at resume_
    cases pos : args[i]? with
    | none => rw [pos] at resume_; contradiction
    | some j =>
      rw [pos] at resume_
      cases Option.some.inj resume_
      refine ⟨_,_,rfl,Aligned.here selected fits ?_⟩
      change Changes g parent (if b then y else n) tail (restoreArgs f.slots args (restoreParents ps s))
        (restoreArgs f.slots args (restoreParents ps (d.slots i s)))
      rw [d.parents]
      exact d.restoreArgs pos safe

private theorem call_transfer (selected : g.findProc? p.name = some q) (fits : Fits g p.stack ks)
    (site : q.code[p.pc]? = some (.step (.call name ts args ws) y n))
    (path : CallPath g p d name ts args y n ws) :
    Together (Matching g) (advance g policy ⟨q,p.pc,s⟩ ks m) (advance g policy ⟨q,p.pc,d.slots p.owner s⟩ ks m) := by
  simp only [advance,site]
  cases path with
  | kept visible ok =>
    rw [show prepareCall (d.slots p.owner s) args ws = prepareCall s args ws from Visibility.call visible]
    cases prepareCall s args ws with
    | error _ => exact .error
    | ok given =>
      cases given with
      | none => exact .ok (.next (.here selected fits (.patch (ok.yesNo false))))
      | some pair =>
        rcases pair with ⟨values,parents⟩
        cases findProc g name with
        | error _ => exact .error
        | ok target =>
          simp only [bind,Except.bind]
          split
          · exact .error
          · simp only [Visibility.exposed,Bool.and_eq_true,List.all_eq_true] at visible
            exact .ok (.next (parked selected fits ok visible.1))
  | @sent target j _ resolved ordinary one pos safe refused =>
    have lookup : findProc g name = .ok target := by unfold findProc; rw [resolved]
    have saved := d.moveArgs (s := s) (List.mem_of_getElem? pos)
    rw [d.prepare one pos]
    cases prep : prepareCall s args ws with
    | error _ => exact .error
    | ok vs =>
      cases vs with
      | none =>
        have nonempty : ws ≠ [] := by intro eq; simp [eq,prepare_empty] at prep
        exact .ok (.next (.here selected fits (.patch (refused nonempty))))
      | some pair =>
        rcases pair with ⟨values,parents⟩
        have bound : j < values.size := by rw [prepare_size prep]; exact (List.getElem?_eq_some_iff.mp pos).1
        simp only [lookup,bind,Except.bind,Except.map,Option.map_some,ordinary,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte,frame,Machine.Frame.save,saved]
        refine .ok (.next (.here resolved (.call selected fits) ?_))
        change Changes g name 0 _ (entrySlots target values) (entrySlots target (d.slots j values))
        rw [d.entered bound]
        exact .patch safe

theorem at_step (selected : g.findProc? p.name = some q) (site : q.code[p.pc]? = some (.step op y n))
    (hit : action g words p = some a) : operation g words p op y n = some a := by
  unfold action Initialization.Flow.action at hit
  rw [selected] at hit
  simpa only [Option.bind_eq_bind,Option.some_bind,site] using hit

private theorem instruction (selected : g.findProc? p.name = some q) (fits : Fits g p.stack ks)
    (site : q.code[p.pc]? = some (.step op y n))
    (hit : operation g d.before.size p op y n = some a) (ok : d.Permitted g a) :
    Together (Matching g) (advance g policy ⟨q,p.pc,s⟩ ks m) (advance g policy ⟨q,p.pc,d.slots p.owner s⟩ ks m) := by
  let run (s : Slots) := do
    let e ← runOp policy s m op
    return Next.next ⟨q,if e.ok then y else n,e.slots⟩ ks e.mem
  have direct : Together (Matching g) (run s) (run (d.slots p.owner s)) := by
    apply (primitive hit ok).bind
    rintro ⟨u,_,m⟩ ⟨v,_,r⟩ ⟨same,mem,h⟩
    cases same
    cases mem
    exact .ok (.next (.here selected fits h))
  cases op
  case call => exact call_transfer selected fits site (callPath hit ok)
  all_goals simp only [advance,site]; exact direct

theorem patch_advance (selected : g.findProc? p.name = some q) (fits : Fits g p.stack ks) (safe : d.SafeAt g p) :
    Together (Matching g) (advance g policy ⟨q,p.pc,s⟩ ks m) (advance g policy ⟨q,p.pc,d.slots p.owner s⟩ ks m) := by
  by_cases eq : d.before = d.after
  · rw [d.same eq]; exact Together.same Matching.same _
  obtain ⟨a,hit,ok⟩ := safe.step eq
  unfold action Initialization.Flow.action at hit
  rw [selected] at hit
  simp only [Option.bind_eq_bind,Option.some_bind] at hit
  cases site : q.code[p.pc]? with
  | none => simp [site] at hit
  | some ins =>
    simp only [site,Option.some_bind] at hit
    cases ins with
    | step op y n => exact instruction selected fits site hit ok
    | jump next =>
      cases Option.some.inj hit
      simp only [advance,site]
      exact .ok (.next (.here selected fits (.patch (ok.pass List.mem_cons_self))))
    | ret b =>
      cases res : resume p b with
      | none => simp [res] at hit
      | some dest =>
        simp only [res,Option.some_bind] at hit
        cases Option.some.inj hit
        obtain ⟨k,rest,rfl,aligned⟩ := returning (s := s) fits res (ok.pass List.mem_cons_self)
        simp only [advance,site]
        exact .ok (.next aligned)
    | fault =>
      have run : advance g policy ⟨q,p.pc,d.slots p.owner s⟩ ks m = advance g policy ⟨q,p.pc,s⟩ ks m := by
        simp only [advance,site]
        have eq := d.unwind s p.owner m
        congr 3
      rw [run]; exact Together.same Matching.same _

theorem Aligned.advance (rel : Aligned g f ks f' ks') :
    Together (Matching g) (Machine.advance g policy f ks m) (Machine.advance g policy f' ks' m) := by
  induction rel with
  | chain _ _ h k => exact h.chain k
  | flip _ h => exact h.flip
  | same => exact Together.same Matching.same _
  | here selected fits h =>
    cases h with
    | same => exact Together.same Matching.same _
    | patch safe => exact patch_advance (p := ⟨_,_,_,_⟩) selected fits safe
  | @parked left rest right f inner exit release =>
    rw [Machine.advance_stack,Machine.advance_stack]
    cases Machine.advance g policy f inner m with
    | error _ => exact .error
    | ok x => exact .ok (Matching.parked exit release x)

theorem Aligned.exec (rel : Aligned g f ks f' ks') (fuel : Nat) :
    Machine.exec g policy fuel f ks m = Machine.exec g policy fuel f' ks' m := by
  induction fuel generalizing f ks f' ks' m with
  | zero => rfl
  | succ fuel ih =>
    have pair := rel.advance (m := m) (policy := policy)
    simp only [Machine.exec]
    generalize Machine.advance g policy f ks m = a at pair ⊢
    generalize Machine.advance g policy f' ks' m = b at pair ⊢
    cases pair with
    | error => rfl
    | ok r =>
      cases r with
      | stop => rfl
      | next h => exact ih h

end Vive.Compiler.Optimization.OwnerDefaults
