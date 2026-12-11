-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.Native.FloatingC.Group.Members
import Vive.Core.Native.WorkerIndex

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

private def connect {members : List (Member p u)} (callees : WorkerIndex Member.key members)
    (claims : List Transfers.Formal) (f : Member p u) (pc : Nat) : Result (PLift (Connects members claims f pc)) := do
  match h : f.request pc with
  | none => return ⟨by simp [Connects, h]⟩
  | some site =>
    let some ⟨g,mem,key⟩ := callees.lookup site.key
      | throw s!"{f.key.1} PC {pc}: missing target {site.name}"
    letI : Decidable (g.key = site.key) := isTrue key
    if valid : (Bridge.mk f pc site g).Valid claims then
      return ⟨by
        intro r same
        cases Option.some.inj (h.symm.trans same)
        exact ⟨g, mem, valid⟩⟩
    else throw s!"{f.key.1} PC {pc}: unsupported call route to {site.name}"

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

/-- Both ordinary and hosted groups validate the same reached members,
    argument retention and root. The call reader supplies the link rule. -/
def inspectMembers {links : Links p u} (ms : List (Member p u)) (name symbol missing : String)
    (check : WorkerIndex Member.key ms → (claims : List Transfers.Formal) →
      (f : Member p u) → (pc : Nat) → Result (PLift (links ms claims f pc))) :
    Result (Image p name symbol u links) := do
  let callees := WorkerIndex.prepare Member.key ms
  let some ⟨root,first,key⟩ := callees.lookup (name,symbol) | throw missing
  let retained ← Transfers.Retention.inspect p (Member.seeds ms)
  let calls ← Certification.all (fun f => Certification.all (check callees retained.claims f) f.pcs) ms
  return ⟨ms,root,first,key,retained,calls.down⟩

def inspect (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (bodies : Member.Index unit.definitions := .prepare _ unit.definitions) : Result (Image p name symbol unit) := do
  let ms ← Member.gather p unit (name,symbol) (index := bodies)
  inspectMembers ms name symbol "missing root in the mixed C group" connect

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
