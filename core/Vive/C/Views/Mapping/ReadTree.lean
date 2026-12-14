-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Tree

/-! Resolve the finite path tree of a worker with a cache of complete subtrees.
    Multiple branches may share an entire continuation. -/
namespace Vive.C.Views.Mapping
variable {find : Program.Resolver}

/-- A keyed cache also carries the proof associated with each key. -/
abbrev Entries (family : String → Type) := List (Sigma family)

def find? {family : String → Type} (name : String) : Entries family → Option (family name)
  | [] => none
  | ⟨k,item⟩::rest => if eq : k = name then some (eq ▸ item) else find? name rest

abbrev Inventory (find : Program.Resolver) := Entries (Port find)
abbrev Receipt (find : Program.Resolver) (w : Worker) (l : String) := {t // Fits find w l t}
abbrev Memo (find : Program.Resolver) (w : Worker) := Entries (Receipt find w)

def directRoutes (site : Call.Site) (caller callee : Vars) :
    Option {rs // site.routes caller callee = some rs ∧ site.preflight = none ∧ ∀ r ∈ rs, r.window = none} := do
  let ⟨rs,hit⟩ ← (site.routes caller callee).attach
  if ok : site.preflight = none ∧ ∀ r ∈ rs, r.window = none then return ⟨rs,hit,ok⟩
  none

private def readLabel (supplied : Inventory find) (w : Worker) (l : String) (before : Memo find w) :
    Nat → Option (Receipt find w l × Memo find w)
  | 0 => none
  | n+1 => do
    if let some tree := find? l before then return (tree,before)
    let keep := fun (r : Receipt find w l) (cache : Memo find w) => (r,⟨l,r⟩::cache)
    match h : w.fetch l with
    | some (.ret _) => return keep ⟨_,.ret h⟩ before
    | some (.jump k) =>
      let (body,cache) ← readLabel supplied w k before n
      return keep ⟨_,.jump h body.property⟩ cache
    | some (.assign _ _ k) =>
      if let some loop := Fixed.read w l then
        let (tail,cache) ← readLabel supplied w loop.val.2 before n
        return keep ⟨_,.fixed loop.property tail.property⟩ cache
      let (body,cache) ← readLabel supplied w k before n
      return keep ⟨_,.assign h body.property⟩ cache
    | some (.branch _ x y) =>
      let (a,left) ← readLabel supplied w x before n
      let (b,both) ← readLabel supplied w y left n
      return keep ⟨_,.branch h a.property b.property⟩ both
    | some (.calculation (.guarded g)) =>
      let (a,left) ← readLabel supplied w g.finish before n
      let (b,both) ← readLabel supplied w g.refusal left n
      return keep ⟨_,.guard_ h a.property b.property⟩ both
    | some (.call site) =>
      let port ← find? site.symbol supplied
      let ⟨routes,binds,ready,direct⟩ ← directRoutes site w.vars port.callee.worker.params
      let k : Target := ⟨port.callee,routes,port.plain,direct⟩
      let (a,left) ← readLabel supplied w site.yes before n
      let (b,both) ← readLabel supplied w site.no left n
      return keep ⟨.call k port.code a b,.call h ready port.linked binds port.route a.property b.property⟩ both
    | _ => none

def assemble (ports : Inventory find) (name : String) : Option (Port find name) := do
  let ⟨f,found⟩ ← (find name).attach
  match plain : f.forward with
  | none =>
    let w := f.worker
    let (body,_) ← readLabel ports w w.entry [] w.blocks.length
    return ⟨⟨f,body,plain,body.property⟩,found⟩
  | some _ => none

end Vive.C.Views.Mapping
