-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.C.Resources.Threaded.System

/-! Resolve each field and its destructor against the emitted typedef.
Ordinary calls use their declared symbols. Threaded returns are
indexed by the jump's unique program counter. -/
namespace Vive.C.Resources.Threaded

def Program.active (p : Program) (reg : Registry) := {reg with walker := some (p.name,p.loops.length)}

private def single (p : Program) (r : Registry) (alias : String) (types : List String) (start : Nat)
    (a : Act) : Option Plan := do
  let (ty,index) := a.place
  guard (ty = alias ∧ start ≤ index)
  let i := index - start
  let source ← types[i]?
  let target ← match a with
    | .drop _ _ name => r.plan source name
    | .descend e => do
      let stage ← p.loops[e.target]?
      guard (source = stage.mode.kind.cType)
      pure <| Plan.link (p.loops.length + e.pc)
  return Plan.field i target

private def instructions (p : Program) (r : Registry) (name : String) (xs : List Clause) : Option Plan := do
  match ← r.types.lookup name with
  | .product fields =>
    xs.foldlM (fun (result : Plan) clause => do
      let .plain act_ := clause | none
      return result.followedBy (← single p r name fields 0 act_)) .done
  | .tagged _ arms =>
    xs.foldrM (fun clause (tail : Plan) => do
      let .tagged elem tag body := clause | none
      guard (elem = name)
      let (start,fields) ← armAt (← body.head?).place.2 arms 0
      let branch ← body.foldlM (fun (sub : Plan) a => do
        return sub.followedBy (← single p r name fields start a)) .done
      return branch.arm tag start tail) .done
  | .array .. => none

private def compileLoop (p : Program) (r : Registry) (s : Loop) : Option Stage := do
  let id := (← s.parts.head?).place.1
  return ⟨s,id,← instructions p r id s.actions⟩

private theorem isLoop (h : compileLoop p r lp = some entry) : entry.loop = lp := by
  unfold compileLoop at h
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp ok
  rw [←Option.some.inj eq]

def prepare (p : Program) (r : Registry) : Option System := do
  let bodies ← p.loops.mapM (compileLoop p (p.active r))
  return ⟨p.name,bodies⟩

private theorem mapped (xs : List Loop) (ok : xs.mapM (compileLoop p r) = some bodies) :
    bodies.map Stage.loop = xs := by
  induction xs generalizing bodies with
  | nil => cases Option.some.inj ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨part,part_,rest⟩ := Option.bind_eq_some.mp ok
    obtain ⟨tail,tail_,eq⟩ := Option.bind_eq_some.mp rest
    rw [←Option.some.inj eq,List.map_cons,isLoop part_,ih tail_]

theorem prepared (ok : prepare p r = some s) : s.program = p := by
  obtain ⟨bodies,body,eq⟩ := Option.bind_eq_some.mp ok
  cases Option.some.inj eq
  simp [System.program,mapped p.loops body]

end Vive.C.Resources.Threaded
