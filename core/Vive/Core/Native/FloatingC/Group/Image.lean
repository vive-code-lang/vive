-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Group.Members

/-!
# A closed set of typed mixed workers in one C unit

The root is the function resolved at the public call target.
Every listed worker has a parsed typed body, and every ordinary
call leads to a member of the set. The witness stores the exact
argument routes, continuation labels, and retention proof for
by-value parameters. Recursive calls can reuse the same member.
Header binding and primitive requirements range over the entire
reached set of definitions.
-/

namespace Vive.Core.Native.FloatingC.Group

open C.Floating (Worker)
open Flow (Request)
variable {p : Checked} {u : C.TranslationUnit}

abbrev Connects (members : List (Member p u)) (claims : List Transfers.Formal) (f : Member p u) (pc : Nat) :=
  ∀ r, f.request pc = some r → ∃ g ∈ members, (Bridge.mk f pc r g).Valid claims

private def connect (members : List (Member p u)) (claims : List Transfers.Formal) (f : Member p u)
    (pc : Nat) : Result (PLift (Connects members claims f pc)) := do
  match h : f.request pc with
  | none => return ⟨by simp [Connects, h]⟩
  | some site =>
    let some ⟨g, mem⟩ := members.attach.find? (·.val.key == site.key)
      | throw s!"{f.key.1} PC {pc}: missing target {site.name}"
    if valid : (Bridge.mk f pc site g).Valid claims then
      return ⟨by
        intro r same
        cases Option.some.inj (h.symm.trans same)
        exact ⟨g, mem, valid⟩⟩
    else throw s!"{f.key.1} PC {pc}: unsupported call route to {site.name}"

def all {ok : α → Prop} (inspect : ∀ x, Result (PLift (ok x))) :
    (xs : List α) → Result (PLift (∀ x ∈ xs, ok x))
  | [] => .ok ⟨by simp⟩
  | a :: rest => do
    let h ← inspect a
    let t ← all inspect rest
    return ⟨List.forall_mem_cons.mpr ⟨h.down,t.down⟩⟩

abbrev Links (p : Checked) (u : C.TranslationUnit) :=
  List (Member p u) → List Transfers.Formal → Member p u → Nat → Prop

/-- The activation and retention data is common to closed groups
    and groups that invoke terminal provider handlers. -/
structure Image (p : Checked) (name symbol : String) (unit : C.TranslationUnit) (links : Links p unit := Connects) where
  members : List (Member p unit)
  root : Member p unit
  head : root ∈ members
  key : root.key = (name,symbol)
  retains : Transfers.Retention p (Member.seeds members)
  calls : ∀ f ∈ members, ∀ i ∈ f.pcs, links members retains.claims f i

def inspect (p : Checked) (name symbol : String) (unit : C.TranslationUnit) : Result (Image p name symbol unit) := do
  let ms ← Member.gather p unit (name,symbol)
  match hit : ms.find? (·.key == (name,symbol)) with
  | none => throw "missing root in the mixed C group"
  | some first =>
    let r ← Transfers.Retention.inspect p (Member.seeds ms)
    let cs ← all (fun f => all (connect ms r.claims f) f.pcs) ms
    return ⟨ms, first, List.mem_of_find?_eq_some hit, by simpa using List.find?_some hit, r, cs.down⟩

namespace Image
variable {links : Links p u}
variable (c : Image p name symbol u links)

abbrev proc := c.root.proc
abbrev worker := c.root.worker
abbrev definition := c.root.view.definition

theorem selected : p.findProc? name = some c.proc := by
  simpa [c.key] using c.root.view.selected

theorem resolved : C.Floating.Program.resolve u.definitions symbol = some c.worker := by
  simpa [c.key] using c.root.resolved

def primitives := c.members.flatMap (·.worker.primitives)
def singleResult := c.primitives.all C.Floating.Primitive.singleResult

theorem contains {f : Member p u} (member : f ∈ c.members) (prim : op ∈ f.worker.primitives) : op ∈ c.primitives :=
  List.mem_flatMap.mpr ⟨f, member, prim⟩

open C.Floating.Header (Profile)

structure Binding (profile : Profile) (text : String) where
  header : C.Floating.Header.Certificate profile text
  placed : ∀ f ∈ c.members, C.Floating.Header.Placed u f.view.definition.text f.worker

def withHeader? (h : C.Floating.Header.Certificate profile text) : Option (c.Binding profile text) :=
  if ok : ∀ f ∈ c.members, f.worker.primitives.isEmpty ∨ C.Floating.Header.Scoped u f.view.definition.text then
    some ⟨h, by simpa [C.Floating.Header.Placed] using ok⟩
  else none

end Image

end Vive.Core.Native.FloatingC.Group
