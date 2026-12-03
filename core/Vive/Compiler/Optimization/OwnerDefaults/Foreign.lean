-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Step

/-! A provider receives the exact same prepared arguments, memory
    and host state. Its reply can be nondeterministic. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference Machine

variable {g : Checked} {p : Site} {d : Patch} {q : CheckedProc}

def SameCall (g : Checked) (args : List Nat) (ws : List CallWindow) (y n : Nat)
    (f : Frame) (ks : List Continuation) (f' : Frame) (ks' : List Continuation) :=
  prepareCall f.slots args ws = prepareCall f'.slots args ws ∧
  ∀ parents out, Aligned g (Provider.resume f args parents y n out) ks (Provider.resume f' args parents y n out) ks'

theorem SameCall.same : SameCall g args ws y n f ks f ks := ⟨rfl,fun _ _ => .same⟩

private theorem here (resolved : findProc g name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
    (selected : g.findProc? p.name = some q) (fits : Fits g p.stack ks) (safe : d.SafeAt g p)
    (site : q.code[p.pc]? = some (.step (.call name types args ws) y n)) :
    SameCall g args ws y n ⟨q,p.pc,s⟩ ks ⟨q,p.pc,d.slots p.owner s⟩ ks := by
  by_cases eq : d.before = d.after
  · rw [d.same eq]; exact SameCall.same
  obtain ⟨a,hit,ok⟩ := safe.step eq
  cases callPath (at_step selected site hit) ok with
  | sent target ordinary _ _ _ _ =>
    unfold findProc at resolved
    rw [target] at resolved
    cases Except.ok.inj resolved
    rw [ordinary] at native
    contradiction
  | kept visible ok =>
    refine ⟨(Visibility.call visible).symm,?_⟩
    intro parents out
    simp only [Visibility.exposed,Bool.and_eq_true,List.all_eq_true] at visible
    apply Aligned.here selected fits
    change Changes g p.name (if out.ok then y else n) p.stack _
      (restoreArgs (moveArgs (d.slots p.owner s) args) args (restoreParents parents out.slots))
    rw [show moveArgs (d.slots p.owner s) args = d.slots p.owner (moveArgs s args) from Visibility.move.symm]
    rw [show restoreArgs (d.slots p.owner (moveArgs s args)) args (restoreParents parents out.slots) =
      d.slots p.owner (restoreArgs (moveArgs s args) args (restoreParents parents out.slots)) from
        (Visibility.restore visible.1 (fun _ _ => rfl)).symm]
    exact .patch (ok.yesNo _)

theorem Aligned.called (rel : Aligned g f ks t ts)
    (found : findProc g name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
    (site : f.proc.code[f.pc]? = some (.step (.call name types args ws) y n)) :
    SameCall g args ws y n f ks t ts := by
  induction rel with
  | same => exact SameCall.same
  | here selected fits diff =>
    cases diff with
    | same => exact SameCall.same
    | patch safe => exact OwnerDefaults.here (p := ⟨_,_,_,_⟩) found native selected fits safe site
  | parked exit release => exact ⟨rfl,fun _ _ => .parked exit release⟩
  | chain h _ left right =>
    obtain ⟨old,forward⟩ := left site
    obtain ⟨next,last⟩ := right (by rw [←h.location.1,←h.location.2]; exact site)
    exact ⟨old.trans next,fun _ _ => (forward _ _).chain (last _ _)⟩
  | flip h ih =>
    obtain ⟨eq,after⟩ := ih (by rw [h.location.1,h.location.2]; exact site)
    exact ⟨eq.symm,fun _ _ => (after _ _).flip⟩

theorem Aligned.provider (rel : Aligned g f ks t ts) (ran : Provider.Call g oracle f ks m host out final) :
    ∃ dst, Provider.Call g oracle t ts m host dst final ∧ Matching g out dst := by
  cases ran with
  | dispatch site prepared resolved native result =>
    obtain ⟨inputs,resume_⟩ := rel.called resolved native site
    rw [rel.location.1,rel.location.2] at site
    rw [inputs] at prepared
    exact ⟨_,.dispatch site prepared resolved native result,.next (resume_ _ _)⟩

end Vive.Compiler.Optimization.OwnerDefaults
