-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Statements

/-!
# Addresses and owners of pthread frames

The caller runs the left arm. A started right arm runs in a new
thread owned at its parent scope address. Direct and serial arms
inherit the surrounding thread. Addresses are relative to the
root invocation.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

def paths : Task → List Path
  | .joined _ l r => [] :: ((paths l).map (false::·) ++ (paths r).map (true::·))
  | _ => []

theorem includes {task : Task} (live : task.locate path = some (.joined s l r)) : path ∈ paths task := by
  induction path generalizing task with
  | nil => simp only [Task.locate,Option.some.injEq] at live; subst task; simp [paths]
  | cons side rest ih =>
    cases task <;> simp only [Task.locate] at live <;> try contradiction
    cases side
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (ih live)))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (ih live)))

def enclosing (address : Path) (owner : Option Path) : Task → Path → Option Path
  | .joined s l r, b::bs =>
    let parent := if b && s.parallel then some address else owner
    enclosing (address ++ [b]) parent (if b then r else l) bs
  | _,_ => owner

def owner (t : Task) (p : Path) := enclosing [] none t p

/-- The path to the descendant crosses the right arm of this
    live parallel scope. -/
def Encloses (task : Task) (key path : Path) :=
  ∃ scope l r rest, task.locate key = some (.joined scope l r) ∧
    scope.parallel ∧ path = key ++ true :: rest

private theorem enclosing_path {task : Task} {path : Path}
    (hit : enclosing start par task path = some owner_) :
    par = some owner_ ∨ ∃ key, owner_ = start ++ key ∧ Encloses task key path := by
  induction path generalizing task start par with
  | nil => exact .inl (by simpa [enclosing] using hit)
  | cons b bs ih =>
    cases task <;> try exact .inl hit
    rename_i scope l r
    unfold enclosing at hit
    rcases ih hit with outer | ⟨key,equal,h,ll,rr,rest,site,parallel,inside⟩
    · split at outer
      · rename_i born
        obtain ⟨rfl,parallel⟩ := Bool.and_eq_true_iff.mp born
        exact .inr ⟨[],by simpa using outer.symm,scope,l,r,bs,rfl,parallel,rfl⟩
      · exact .inl outer
    · refine .inr ⟨b::key,by simpa only [List.append_assoc,List.singleton_append] using equal,
        h,ll,rr,rest,site,parallel,by simp [inside]⟩

theorem owner_site (hit : owner task path = some key) : Encloses task key path := by
  rcases enclosing_path hit with bad | ⟨_,rfl,nested⟩
  · contradiction
  · exact nested

theorem owner_shorter (h : owner task path = some ancestor) : ancestor.length < path.length := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := owner_site h
  simp

theorem not_self : owner task path ≠ some path := fun h => Nat.lt_irrefl _ (owner_shorter h)

end Vive.C.Service.Body.Scheduling.Threads
