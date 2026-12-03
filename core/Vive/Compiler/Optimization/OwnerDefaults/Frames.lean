-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Transfer
import Vive.Core.Reference.Provider.Invocation

/-! A difference may be in the running frame or in a saved caller.
    In the latter case the callee has identical inputs. Resuming it
    restores the proof in its caller, including on a refusal. -/
namespace Vive.Compiler.Optimization.OwnerDefaults
open Core Reference Machine ParallelReturn

inductive Fits (g : Checked) : List Caller → List Continuation → Prop
  | root : Fits g [] rest
  | call (caller : g.findProc? name = some f.proc) (outer : Fits g cs rest) :
    Fits g (⟨name,args,y,n⟩ :: cs) (⟨f,args,ps,y,n⟩ :: rest)

inductive Aligned (g : Checked) : Frame → List Continuation → Frame → List Continuation → Prop
  | same : Aligned g f ks f ks
  | here (selected : g.findProc? name = some proc) (fits : Fits g cs ks)
      (diff : Changes g name pc cs s t) : Aligned g ⟨proc,pc,s⟩ ks ⟨proc,pc,t⟩ ks
  | parked (exit : ∀ ok out, Aligned g (resumeCaller left ok out) ks (resumeCaller right ok out) ks)
      (release : ∀ m, unwind (left :: ks) m = unwind (right :: ks) m) :
      Aligned g f (inner ++ left :: ks) f (inner ++ right :: ks)

  | chain (left : Aligned g f ks a bs) (right : Aligned g a bs t ts) : Aligned g f ks t ts
  | flip (pair : Aligned g f ks t ts) : Aligned g t ts f ks

theorem Aligned.location (h : Aligned g f ks t ts) : f.proc = t.proc ∧ f.pc = t.pc := by
  induction h
  case chain _ _ x y => exact ⟨x.1.trans y.1, x.2.trans y.2⟩
  case flip _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  all_goals exact ⟨rfl,rfl⟩

inductive Matching (g : Checked) : Next → Next → Prop
  | stop : Matching g (.stop out mem) (.stop out mem)
  | next (h : Aligned g f ks f' ks') : Matching g (.next f ks mem) (.next f' ks' mem)

theorem Matching.same (x : Next) : Matching g x x := by
  cases x <;> first | exact .stop | exact .next .same

theorem Together.chain (ab : Together (Matching g) a b) (bc : Together (Matching g) b c) :
    Together (Matching g) a c := by
  cases ab with
  | error => exact bc
  | ok ab =>
    cases bc with
    | ok bc =>
      cases ab with
      | stop => exact .ok bc
      | next h => cases bc with | next k => exact .ok (.next (h.chain k))

theorem Matching.flip (h : Matching g a b) : Matching g b a := by
  cases h with
  | stop => exact .stop
  | next h => exact .next h.flip

theorem Together.flip (ab : Together (Matching g) a b) : Together (Matching g) b a := by
  cases ab with
  | error => exact .error
  | ok h => exact .ok h.flip

theorem Matching.parked
    (exit : ∀ ok out, Aligned g (resumeCaller left ok out) ks (resumeCaller right ok out) ks)
    (release : ∀ m, unwind (left :: ks) m = unwind (right :: ks) m) (x : Next) :
    Matching g (withCaller left ks x) (withCaller right ks x) := by
  cases x with
  | next => exact .next (.parked exit release)
  | stop out mem =>
    cases out with
    | returned => exact .next (exit _ _)
    | fault => simp only [withCaller,release]; exact .stop

private theorem unwind_head (k : Continuation) (ks : List Continuation) (mem : Memory) :
    unwind (k :: ks) mem = unwind ks (k.caller.slots.foldr Visibility.dispose mem) := by
  simp only [unwind,Destruction.unwindValues,List.map_cons,List.flatMap_cons,List.foldl_append,List.foldl_reverse,
    List.foldr_filterMap,id_eq]
  rw [← Array.foldr_toList]
  congr 2
  funext v m
  cases v <;> rfl

variable {p : Site} {d : Patch} {q : CheckedProc}

theorem parked (selected : g.findProc? p.name = some q) (fits : Fits g p.stack ks)
    (ok : d.Permitted g (.pass [p.goto y,p.goto n])) (visible : ∀ i ∈ args, p.visible i) :
    Aligned g f (Provider.save ⟨q,p.pc,s⟩ args parents y n :: ks)
      f (Provider.save ⟨q,p.pc,d.slots p.owner s⟩ args parents y n :: ks) := by
  apply Aligned.parked (inner := [])
  · intro b out
    simp only [resumeCaller,Provider.save]
    apply Aligned.here selected fits
    rw [show moveArgs (d.slots p.owner s) args = d.slots p.owner (moveArgs s args) from Visibility.move.symm]
    rw [show restoreArgs (d.slots p.owner (moveArgs s args)) args (restoreParents parents out) =
      d.slots p.owner (restoreArgs (moveArgs s args) args (restoreParents parents out)) from
        (Visibility.restore visible (fun _ _ => rfl)).symm]
    exact .patch (ok.yesNo b)
  · intro m
    rw [unwind_head,unwind_head]
    simp only [Provider.save]
    rw [show moveArgs (d.slots p.owner s) args = d.slots p.owner (moveArgs s args) from Visibility.move.symm,d.unwind]

private theorem positioned (args : List Nat) (h : i ∈ args) : args[args.idxOf i]? = some i := by
  induction args with
  | nil => contradiction
  | cons n xs ih =>
    by_cases eq : n = i
    · simp [eq]
    · rw [List.idxOf_cons,show (n == i) = false by simp [eq]]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

inductive CallPath (g : Checked) (p : Site) (d : Patch)
    (name : String) (ts : List Ty) (args : List Nat) (y n : Nat) : List CallWindow → Prop
  | kept (read : Visibility.exposed p.visible (.call name ts args ws))
      (ok : d.Permitted g (.pass [p.goto y,p.goto n])) : CallPath g p d name ts args y n ws
  | sent (resolved : g.findProc? name = some target) (ordinary : target.decl.nativeLeaf = none)
      (one : args.count p.owner = 1) (at_ : args[j]? = some p.owner)
      (ok : d.SafeAt g ⟨name,0,j,⟨p.name,args,y,n⟩ :: p.stack⟩)
      (refused : ws ≠ [] → d.SafeAt g (p.goto n)) : CallPath g p d name ts args y n ws

private theorem child_spec (hit : child g p name args y n = some dest) :
    ∃ target, g.findProc? name = some target ∧ target.decl.nativeLeaf = none ∧ args.count p.owner = 1 ∧
      dest = ⟨name,0,args.idxOf p.owner,⟨p.name,args,y,n⟩ :: p.stack⟩ := by
  unfold child Initialization.Flow.child at hit
  simp only [guard] at hit
  split at hit <;> try contradiction
  rename_i one
  simp only [pure,Option.bind_eq_bind,Option.some_bind] at hit
  split at hit <;> try contradiction
  simp only [pure,Option.some_bind] at hit
  cases found : g.findProc? name with
  | none => rw [found] at hit; contradiction
  | some target =>
    rw [found] at hit
    simp only [Option.some_bind] at hit
    split at hit <;> try contradiction
    rename_i valid
    cases Option.some.inj hit
    have ordinary : target.decl.nativeLeaf = none := by simpa using (Bool.and_eq_true_iff.mp valid).1
    exact ⟨target,rfl,ordinary,beq_iff_eq.mp one,rfl⟩

theorem callPath (hit : operation g d.before.size p (.call name ts args ws) y n = some a)
    (ok : d.Permitted g a) : CallPath g p d name ts args y n ws := by
  have fallback (ws) (h : (if Visibility.exposed p.visible (.call name ts args ws)
      then some (.pass [p.goto y,p.goto n]) else none) = some a) : CallPath g p d name ts args y n ws := by
    split at h
    · cases Option.some.inj h; exact .kept (by assumption) ok
    · contradiction
  simp only [operation,Initialization.Flow.operation] at hit
  split at hit
  · rename_i passing
    obtain ⟨dest,entered,rfl⟩ := Option.map_eq_some'.mp hit
    obtain ⟨target,found,ordinary,one,rfl⟩ := child_spec entered
    apply CallPath.sent found ordinary one (positioned args (List.contains_iff_mem.mp passing))
    · apply ok.pass; cases ws <;> simp
    · intro nonempty; apply ok.pass; cases ws <;> first | contradiction | simp
  · exact fallback _ hit

end Vive.Compiler.Optimization.OwnerDefaults
