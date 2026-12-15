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
  (n sym : String) → Result (Leaf p u n sym)

private def connect {members : List (Member p u)} (callees : WorkerIndex Member.key members) (claims : List Transfers.Formal)
    (bodies : Member.Index u.definitions) (read : Resolve p u) (bits : Thunk (Decidable (OnlyBits members))) (caller : Member p u) (pc : Nat) :
    Result (PLift (Connects members claims caller pc)) := do
  match hit : caller.request pc with
  | none => return ⟨by simp [Connects,hit]⟩
  | some site =>
    match present : bodies.get (·.name) site.site.symbol with
    | some _ =>
      let some ⟨g,mem,key⟩ := callees.lookup site.key
        | throw s!"{caller.key.1} PC {pc}: missing ordinary target {site.name}"
      letI : Decidable (g.key = site.key) := isTrue key
      if path : (Bridge.mk caller pc site g).Valid claims then
        return ⟨fun _ eq => by cases Option.some.inj (hit.symm.trans eq); exact .inl ⟨g,mem,path⟩⟩
      else throw s!"{caller.key.1} PC {pc}: unsupported ordinary route to {site.name}"
    | none =>
      let leaf ← read site.name site.site.symbol
      let s : Site caller site := ⟨leaf,(C.Scalar.Worker.indexedWith bodies site.site.symbol).symm.trans present⟩
      letI := bits.get
      if path : s.Valid ∧ (s.leaf.guardsWords ∨ OnlyBits members) then
        return ⟨fun _ eq => by cases Option.some.inj (hit.symm.trans eq); exact .inr ⟨s,path⟩⟩
      else throw s!"{caller.key.1} PC {pc}: unsupported mixed route to {site.name}"

def inspect (p : Checked) (name sym : String) (u : C.TranslationUnit)
    (bodies : Member.Index u.definitions := .prepare _ u.definitions) : Result (Image p name sym u) := do
  let ms ← Member.gather p u (name,sym) (fun key => (bodies.get (·.name) key.2).isSome) bodies
  let read := (reader p u).lookup
  let bits := Thunk.mk fun _ => inferInstanceAs (Decidable (OnlyBits ms))
  Group.inspectMembers ms name sym "missing mixed root in the C unit" fun callees claims =>
    connect callees claims bodies read bits

end Vive.Core.Native.FloatingC.Hosted
