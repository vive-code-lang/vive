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

def Older (at_ : Path) (owner : Option Path) := ∀ p, owner = some p → p.length < at_.length

private theorem older {path : Path} (h : Older start par) :
    Older (start++path) (enclosing start par t path) := by
  induction path generalizing par start t with
  | nil => simpa [enclosing] using h
  | cons b more ih =>
    have grow : Older (start++[b]) par := by
      intro p hp
      have := h p hp
      simp only [List.length_append,List.length_singleton]
      omega
    have fresh : Older (start++[b]) (some start) := by
      intro p hp
      cases Option.some.inj hp
      simp
    have len : Older (start++b::more) par := by
      intro p hp
      have := h p hp
      simp only [List.length_append,List.length_cons]
      omega
    cases t <;> first | exact len | skip
    rename_i s l r
    unfold enclosing
    have parent : Older (start++[b]) (if b && s.parallel then some start else par) := by split <;> assumption
    simpa only [List.append_assoc,List.singleton_append] using ih (t := if b then r else l) parent

theorem owner_shorter (h : owner task path = some ancestor) : ancestor.length < path.length :=
  older (start := []) (par := none) (t := task) (path := path) (by intro p eq; cases eq) ancestor h

theorem not_self : owner task path ≠ some path := fun h => Nat.lt_irrefl _ (owner_shorter h)

end Vive.C.Service.Body.Scheduling.Threads
