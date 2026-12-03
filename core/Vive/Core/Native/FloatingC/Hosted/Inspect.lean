-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Hosted.Routes

/-!
# Inspecting all workers and handlers in one mixed program

Gather the ordinary definitions through the parsed calls and
validate their complete bodies. For a terminal target, recover
the parsed C handler and bind it to the source native operation.
The usual retention analysis covers by-value parameters of each
ordinary child.
-/

namespace Vive.Core.Native.FloatingC.Hosted

open Group (Member Bridge)
open Flow (Request)
variable {p : Checked} {u : C.TranslationUnit}

abbrev Resolve (p : Checked) (u : C.TranslationUnit) :=
  (n sym : String) → Result (Ambient.Leaf p u.definitions n sym)

private def connect (members : List (Member p u)) (claims : List Transfers.Formal)
    (bodies : Member.Index u.definitions) (read : Resolve p u) (caller : Member p u) (pc : Nat) :
    Result (PLift (Connects members claims caller pc)) := do
  match hit : caller.request pc with
  | none => return ⟨by simp [Connects,hit]⟩
  | some site =>
    match present : bodies.get (·.name) site.site.symbol with
    | some _ =>
      let some ⟨g,mem⟩ := members.attach.find? (·.val.key == site.key)
        | throw s!"{caller.key.1} PC {pc}: missing ordinary target {site.name}"
      if path : (Bridge.mk caller pc site g).Valid claims then
        return ⟨fun _ eq => by cases Option.some.inj (hit.symm.trans eq); exact .inl ⟨g,mem,path⟩⟩
      else throw s!"{caller.key.1} PC {pc}: unsupported ordinary route to {site.name}"
    | none =>
      let leaf ← read site.name site.site.symbol
      let s : Site caller site := ⟨leaf,(C.Scalar.Worker.indexedWith bodies site.site.symbol).symm.trans present⟩
      if path : s.Valid then
        return ⟨fun _ eq => by cases Option.some.inj (hit.symm.trans eq); exact .inr ⟨s,path⟩⟩
      else throw s!"{caller.key.1} PC {pc}: unsupported numeric route to {site.name}"

def inspect (p : Checked) (name sym : String) (u : C.TranslationUnit) : Result (Image p name sym u) := do
  let bodies := C.Scalar.DefinitionIndex.prepare C.Floating.Parser.parseWorker u.definitions
  let ms ← Member.gather p u (name,sym) (fun key => (bodies.get (·.name) key.2).isSome)
  match hit : ms.find? (·.key == (name,sym)) with
  | none => throw "missing mixed root in the C unit"
  | some first =>
    let r ← Transfers.Retention.inspect p (Member.seeds ms)
    let read := Ambient.lookup p u.definitions
    let cs ← Group.all (fun f => Group.all (connect ms r.claims bodies read f) f.pcs) ms
    return ⟨ms,first,List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit,r,cs.down⟩

end Vive.Core.Native.FloatingC.Hosted
