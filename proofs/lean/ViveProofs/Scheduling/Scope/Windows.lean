-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Windows.Scan
import ViveProofs.Scheduling.Scope.Windows.Check
import ViveProofs.Effects.Generation.Rows

/-! S-TASK-002. Every scope in a function contributing task roots
    has a capture check. For a mutable partition the source windows,
    in either order, share one incoming edit formal. The cuts resolve
    to matching lexical bindings. The final cut is the root’s original
    length and its binding survives the setup on every lexical path.
    After the ordered-endpoint guards, the windows cover every byte
    below that extent exactly once. -/

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

private abbrev Seeds := Array TaskCall

private def Includes (a b : Seeds) := ∀ x ∈ a, x ∈ b

private theorem Includes.refl (a) : Includes a a := fun _ hit => hit
private theorem Includes.trans (a : Includes x y) (b : Includes y z) : Includes x z := fun n hit => b n (a n hit)

private def enqueue (site : Site) (path : String) (mutable : Bool) (name : String) (seeds : Seeds) :
    Except String (ForInStep Seeds) := .ok (.yield (seeds.push (name,site,path,mutable)))

private theorem enrolled {xs : Array String}
    (ran : forIn xs prior (enqueue site path mutable) = .ok last) :
    Includes prior last ∧ ∀ name ∈ xs, (name,site,path,mutable) ∈ last := by
  apply accumulates (claim := fun name seeds => (name,site,path,mutable) ∈ seeds)
    ran Includes.refl Includes.trans (fun h sub => sub _ h)
  intro name seeds out ok
  cases ok
  exact ⟨_,rfl,fun _ hit => by simp [hit],by simp⟩

/-- In a mutable parent, control through the first partition checks
    only the extent of the incoming edit root. Its later statements
    can use the root for both reads and writes. -/
def ParentControl (types : TypeEnv) (fn : CheckedFunction) (xs : Array Stmt) : Option Nat → Prop
  | none => pureBlock types fn xs = .ok ()
  | some i => pureBlock types fn (xs.extract 0 (i+1)) .extent = .ok () ∧
      pureBlock types fn (xs.extract (i+1) xs.size) .editable = .ok ()

private def Added (types : TypeEnv) (f : CheckedFunction) (seeds : Seeds) :=
  f.effects.contains "spawn" → ∀ body, checkedStatements f = some body →
    ∃ first edit, scanScopes types f body = .ok (first,edit) ∧ (first.isSome → ParentControl types f body edit) ∧
      ∀ site, first = some site → ∀ name ∈ f.calls, (name,site,f.path,edit.isSome) ∈ seeds

private theorem Added.more (h : Added types f a) (more : Includes a b) : Added types f b := by
  intro marked body found
  obtain ⟨first,edit,ran,control,seeds⟩ := h marked body found
  exact ⟨first,edit,ran,control,fun site flag name hit => more _ (seeds site flag name hit)⟩

private theorem roots_all (ok : taskRoots m = .ok roots) : ∀ f ∈ m.functions, Added m.types f roots := by
  unfold taskRoots at ok
  obtain ⟨_,loop,done_⟩ := Vive.Core.Result.bind_ok ok
  cases done_
  refine (accumulates (claim := Added m.types) loop Includes.refl Includes.trans Added.more ?_).2
  intro fn prior out ran
  dsimp only at ran
  by_cases marked : fn.effects.contains "spawn"
  case neg =>
    rw [if_neg marked] at ran
    cases ran
    exact ⟨_,rfl,Includes.refl _,fun use => (marked use).elim⟩
  simp only [marked,↓reduceIte,pure_bind] at ran
  cases pass : checkedStatements fn with
  | none =>
    rw [pass] at ran
    cases ran
    exact ⟨_,rfl,Includes.refl _,fun _ _ hit => by simp [pass] at hit⟩
  | some body =>
    rw [pass] at ran
    obtain ⟨⟨first,edit⟩,read,more⟩ := Vive.Core.Result.bind_ok ran
    cases first with
    | none =>
      cases more
      refine ⟨_,rfl,Includes.refl _,?_⟩
      intro _ xs h
      cases Option.some.inj (pass.symm.trans h)
      exact ⟨none,edit,read,by simp⟩
    | some site =>
      have appends : ParentControl m.types fn body edit ∧ ∃ last, out = .yield last ∧
          forIn fn.calls prior (enqueue site fn.path edit.isSome) = .ok last := by
        cases edit <;> dsimp only at more
        case' some =>
          obtain ⟨_,before,more⟩ := Vive.Core.Result.bind_ok more
          obtain ⟨_,after,more⟩ := Vive.Core.Result.bind_ok more
          refine ⟨⟨before,after⟩,?_⟩
        case' none =>
          obtain ⟨_,control,more⟩ := Vive.Core.Result.bind_ok more
          refine ⟨control,?_⟩
        all_goals
          obtain ⟨last,ran,eq⟩ := Vive.Core.Result.bind_ok more
          exact ⟨last,(Except.ok.inj eq).symm,ran⟩
      obtain ⟨control,last,rfl,run⟩ := appends
      obtain ⟨before,new⟩ := enrolled run
      refine ⟨_,rfl,before,?_⟩
      intro _ xs h
      cases Option.some.inj (pass.symm.trans h)
      exact ⟨some site,edit,read,fun _ => control,fun _ eq => Option.some.inj eq ▸ new⟩

/-- Each marked function with a statement body has a successful
    scope scan. When it has a lexical scope, the worker queue
    receives its calls tagged with the parent's site and mode. -/
theorem task_roots (ok : taskRoots m = .ok roots) (fn : f ∈ m.functions)
    (marked : f.effects.contains "spawn") (body : checkedStatements f = some xs) :
    ∃ first edit, scanScopes m.types f xs = .ok (first,edit) ∧
      ∀ site, first = some site → ∀ name ∈ f.calls, (name,site,f.path,edit.isSome) ∈ roots := by
  obtain ⟨first,edit,ran,_,seeds⟩ := roots_all ok _ fn marked _ body
  exact ⟨first,edit,ran,seeds⟩

theorem task_body (ok : taskRoots m = .ok roots) (fn : f ∈ m.functions)
    (marked : f.effects.contains "spawn") (body : checkedStatements f = some xs)
    (scan : scanScopes m.types f xs = .ok (some site,edit)) : ParentControl m.types f xs edit := by
  obtain ⟨_,_,ran,control,_⟩ := roots_all ok _ fn marked _ body
  cases Except.ok.inj (scan.symm.trans ran)
  exact control rfl

/-- Every lexical scope contributes a parent scan and a worklist
    entry for each call of its parent. A mutable scope promotes
    the parent's calls to mutable access. -/
theorem roots_at {i : Nat} (ok : taskRoots m = .ok roots) (fn : f ∈ m.functions)
    (marked : f.effects.contains "spawn") (body : checkedStatements f = some xs)
    (index : xs[i]? = some st) (at_ : Encloses group raw st) :
    ∃ mode outer site, checkScope m.types f xs (cutoff st i group) group raw = .ok mode ∧
      (mode = true → outer = true) ∧ ∀ name ∈ f.calls, (name,site,f.path,outer) ∈ roots := by
  obtain ⟨first,edit,scan,seed⟩ := task_roots ok fn marked body
  obtain ⟨found,mode,read,policy⟩ := scan_scope scan index at_
  obtain ⟨site,eq⟩ := Option.isSome_iff_exists.mp found
  exact ⟨mode,edit.isSome,site,read,policy,seed site eq⟩

theorem Target.called (covers : Effects.Generation.CallsCovered f) (hit : Target f e name) : name ∈ f.calls := by
  apply covers e.site.key name
  unfold Target at hit
  cases h : f.exprs[e.site.key]? <;> simp [h] at *
  exact hit

/-- The ordinary target of each child and foreground is among the
    exact seeds passed to the worker purity check. -/
theorem queue_workers {i : Nat} (ok : taskRoots m = .ok roots) (fn : f ∈ m.functions)
    (marked : f.effects.contains "spawn") (body : checkedStatements f = some xs)
    (index : xs[i]? = some st) (at_ : Encloses group raw st) (covers : Effects.Generation.CallsCovered f) :
    ∃ plan mode outer site, CheckedScope m.types f (xs.extract 0 (cutoff st i group)) group raw mode plan ∧
      (mode = true → outer = true) ∧
      ∀ w ∈ plan.workers, ∃ name, Target f w.call name ∧ (name,site,f.path,outer) ∈ roots := by
  obtain ⟨mode,outer,site,run,policy,seed⟩ := roots_at ok fn marked body index at_
  obtain ⟨plan,checked⟩ := checkedScope run
  refine ⟨plan,mode,outer,site,checked,policy,?_⟩
  intro w hit
  obtain ⟨name,target⟩ := checked.targets w hit
  exact ⟨name,target,seed _ (target.called covers)⟩

end ViveProofs.Scheduling.Scope.Windows
