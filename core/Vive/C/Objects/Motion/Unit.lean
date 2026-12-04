-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Motion.Execution
import Vive.C.Objects.Motion.Worker

namespace Vive.C.Objects.Motion
open Machine (Code)
private abbrev Functions := Machine.Index

inductive Corresponds : Option Body → Option Code → Prop where
  | absent : Corresponds none none
  | some (p : Pair h c) : Corresponds (some h) (some c)

abbrev Catalog (hot : Bodies) (cold : Group.Resolver) := ∀ name, Corresponds (hot name) (cold name)

private def names (t : Functions u) := t.entries.map (fun row => row.2.worker.name)

private theorem missing (t : Functions u) (outside : name ∉ names t) : t.resolve name = none := by
  unfold Machine.Index.resolve Scalar.DefinitionIndex.get
  cases hit : t.find (·.worker.name) name with
  | none => rfl
  | some row =>
    have known : row ∈ t.entries := List.mem_of_find?_eq_some hit
    exact (outside (List.mem_map.mpr ⟨row,known,(t.selected hit).2.2⟩)).elim

private theorem built (t : Functions u) (hit : t.resolve name = some c) :
    Machine.build (Machine.support u.declarations) c.signed c.worker = c := by
  rw [t.exact] at hit
  obtain ⟨_,_,_,_,eq⟩ := Machine.definition hit
  exact eq

variable {u v : TranslationUnit} (h : Functions u) (c : Functions v)

private def check (same : u.declarations = v.declarations) (name : String) :
    Except String (PLift (Corresponds ((table h) name) (c.resolve name))) := do
  match a : h.resolve name, b : c.resolve name with
  | some p,some q =>
    if mode : p.signed = q.signed then
      let pair ← inspect p q (fun e => by
        rw [← built h a,← built c b,same,e,mode])
      return ⟨by rw [table,a]; exact .some pair⟩
    throw s!"{name}: conditional return type differs"
  | none,none => return ⟨by rw [table,a]; exact .absent⟩
  | _,_ => throw s!"{name}: a conditional definition is missing"

private def each (same : u.declarations = v.declarations) :
    (syms : List String) → Except String (PLift (∀ name ∈ syms, Corresponds ((table h) name) (c.resolve name)))
  | [] => .ok ⟨by simp⟩
  | sym::syms => do
    let have_ ← check h c same sym
    let tail ← each same syms
    return ⟨List.forall_mem_cons.mpr ⟨have_.down,tail.down⟩⟩

def validate (h : Functions u) (c : Functions v) : Except String (PLift (Catalog (table h) c.resolve)) := do
  if same : u.declarations = v.declarations ∧ names h = names c then
    let all ← each h c same.1 (names h)
    return ⟨by
      intro name
      by_cases known : name ∈ names h
      · exact all.down name known
      · rw [table,missing h known,missing c (same.2 ▸ known)]
        exact .absent⟩
  throw "the conditional units have different declarations or worker symbols"

abbrev Linked (u v : TranslationUnit) := Catalog (table (Machine.Index.prepare u)) (Machine.Index.prepare v).resolve

def link (u v : TranslationUnit) : Except String (PLift (Linked u v)) :=
  validate (Machine.Index.prepare u) (Machine.Index.prepare v)

end Vive.C.Objects.Motion
