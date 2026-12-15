-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Registry
import Vive.C.Resources.Threaded.System

/-! Resolve each field and its destructor against the emitted typedef.
Ordinary calls use their declared symbols. Threaded returns are
indexed by the jump's unique program counter. -/
namespace Vive.C.Resources.Threaded

def Program.active (p : Program) (reg : Registry) := {reg with walker := some (p.name,p.loops.length)}

private def leaf (p : Program) (r : Registry) (ty : String) : Act → Option Plan
  | .drop _ _ name => r.plan ty name
  | .descend e => do
    let stage ← p.loops[e.target]?
    guard (ty = stage.mode.cType)
    return .link (p.loops.length + e.pc)

private def groups (depth : Nat) : List Clause → Option (List (Selector × List Clause))
  | [] => some []
  | c :: cs => do
    let key ← c.path[depth]?
    let rest ← groups depth cs
    if let (first,tail) :: tail_ := rest then
      if first = key then return (key,c :: tail) :: tail_
    return (key,[c]) :: rest

private def memberAt (fields : Array String) (origin : Nat) : Selector → Option (Nat × String)
  | .field i => do
    guard (origin ≤ i)
    let pos := i-origin
    return (pos,← fields[pos]?)
  | _ => none

private def indexAt (count : Nat) (elem : String) : Selector → Option (Nat × String)
  | .item i => if i < count then some (i,elem) else none
  | _ => none

private abbrev Lower := String → Path → List Clause → Option Plan

private def lifted (lower : Lower) (lookup : Selector → Option (Nat × String))
    (path : Path) (body : List Clause) : Option Plan := do
  let parts ← groups path.length body
  parts.foldlM (fun (out : Plan) (selector,group) => do
    let (loc,str) ← lookup selector
    let child ← lower str (path ++ [selector]) group
    return out.followedBy (Plan.field loc child)) .done

private def tagged (lower : Lower) (base : String) (decl : List (List String))
    (path : Path) (body : List Clause) :=
  let table := armTable decl
  body.foldrM (fun clause (tail : Plan) => do
    let .tagged elem area tag calls := clause | none
    guard (elem = base ∧ area = path)
    let first ← calls.head?
    let .field i ← first.place.2[path.length]? | none
    let (start,fields) ← table[i]?
    let b ← lifted lower (memberAt fields start) path (calls.map Clause.plain)
    return b.arm tag start tail) .done

private def instructions (p : Program) (r : Registry) (base : String) : Nat → Lower
  | 0,_,_,_ => none
  | fuel+1,name,path,xs => do
    if xs.isEmpty then return .done
    if let [.plain part] := xs then
      if part.place = (base,path) then return ← leaf p r name part
    let down := instructions p r base fuel
    match ← r.types.lookup name with
    | .cell _ | .arrayPrefix _ | .object _ => none
    | .product fields => lifted down (memberAt fields.toArray 0) path xs
    | .nullable fields =>
      let [.nullable elem key tag calls] := xs | none
      guard (elem = base ∧ key.take path.length = path)
      let active ← lifted down (memberAt fields.toArray 0) path (calls.map Clause.plain)
      return .nullable (key.drop path.length) tag active
    | .tagged _ arms => tagged down base arms path xs
    | .array n elem => lifted down (indexAt n elem) path xs

private def layout (s : Loop) (r : Registry) :=
  if let .cell name routes := s.mode then decide (r.types.lookup name = some (Layout.cell routes)) else true

private def compileLoop (p : Program) (r : Registry) (s : Loop) : Option Stage := do
  guard (layout s r)
  let id := (← s.parts.head?).place.1
  return ⟨s,id,← instructions p r id (r.types.length+1) id [] s.actions⟩

private theorem isLoop (h : compileLoop p r lp = some entry) : entry.loop = lp := by
  unfold compileLoop at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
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
