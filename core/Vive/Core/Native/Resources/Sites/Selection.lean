-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Sites.Parser
import Vive.Core.Native.WorkerPrototype
import Vive.Core.Native.Lowering

/-! The selected source sites consist of reachable .drop instructions
for managed storage, arrays and named types. The public worker
frame supplies the actual slot declaration and location plan. -/
namespace Vive.Core.Native.Resources.Sites

structure Site where
  pc : Nat
  receiver : Nat
  ty : Ty
  yes : Nat
  no : Nat
  deriving Repr,DecidableEq

def eligible : Ty → Bool
  | .owner | .array .. | .arrayPrefix .. | .named .. | .cell .. | .buf .. | .slots .. | .compact .. | .destinations .. | .destination .. => true
  | _ => false

def site (slots : Array Slot) : Instr × Nat → Option Site
  | (.step (.drop i) y n,pc) => do
    let t ← slots[i]?
    guard (eligible t.ty)
    return ⟨pc,i,t.ty,y,n⟩
  | _ => none

def selection (q : CheckedProc) := q.reachable.map (List.filterMap (site q.decl.slots.toArray))

def uses (q : CheckedProc) :=
  let slots := q.decl.slots.toArray
  q.code.any fun i => (site slots (i,0)).isSome

def applicable (p : Vive.Core.Checked) := p.procs.any uses

def signature (e : Emitter) := e.signature (if e.frames.privateBanks.contains e.proc.decl.name then "_body" else "")

def expected (layout : Layout) (ty : Ty) :=
  match ty with | .owner => "vv_owner_drop" | _ => layout.dropName ty

def home (e : Emitter) (i : Nat) := C.Scalar.Parser.parsePlace (e.place i)

def bound (e : Emitter) (s : Site) (c : C.Resources.Sites.Call) :=
  home e s.receiver = some c.place ∧ c.symbol = expected e.layout s.ty ∧ c.next = C.label s.yes

instance : Decidable (bound e s c) := by unfold bound; infer_instance

def read (e : Emitter) (defs : List String) (profile : C.Service.Profile) (s : Site) :=
  C.WorkerSource.readAt C.Resources.Sites.parse defs profile (signature e) (C.label s.pc)

end Vive.Core.Native.Resources.Sites
