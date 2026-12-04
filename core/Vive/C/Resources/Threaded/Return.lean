-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Parser
import Vive.C.Resources.Header

/-! Link the serialized parent pointer and ticket to the decoded
resume label in the actual function. At the free hook, recover
the original allocation identity through the restored base. -/
namespace Vive.C.Resources.Threaded

structure Image (texts : List String) (name : String) where
  program : Program
  location : Location
  parsed : read texts name = some (program,location)
  routes : program.closed

def inspect (texts : List String) (name : String) : Option (Image texts name) :=
  match hit : read texts name with
  | none => none
  | some (p,loc) => if ok : p.closed then some ⟨p,loc,hit,ok⟩ else none

theorem Image.tokens (image : Image texts sym) :
    ∃ ts, Location.get? texts image.location = some ts ∧ parse ts = some image.program :=
  issued image.parsed

/-- Capacity belongs to the original allocation. The physical free takes the
    restored pointer from data and resets both counters, which the walker has
    borrowed for its own cursor and return code. -/
def Resident.finish (r : Resident) (free : Retire) (initial : Storage) (base : Address) := do
  let (cleared,space) ← free (r.restore initial base)
  return (cleared,{space with capacity := initial.capacity})

theorem Resident.finished (r : Resident) (s : Storage) :
    r.finish retire s (.start s.pointer) = some (s.cleared,s.allocation) := rfl

def visit (g : Geometry) (stage : Loop) (parents : Address → Option Resident)
    (parent base : Address) (index : Nat) (site : Site) (payload : Storage) :=
  let child := member g base site.elem index site.path
  let entered := Resident.enter g stage.mode payload (some parent) site.ticket
  let left := (entered.pick 0).leave g child
  resume g parents stage.dispatch site left

theorem Image.returned (artifact : Image texts name) (e : Site) (edge : e ∈ artifact.program.sites)
    (g : Geometry) (parents : Address → Option Resident) (saved : Resident) (s : Storage)
    (usable : saved.mode.position index = index) (previous : parents parent = some (saved.pick index)) :
    ∃ stage, artifact.program.loops[e.target]? = some stage ∧
      visit g stage parents parent base index e s = some ⟨parent,base,index,e.pc⟩ := by
  obtain ⟨child,target,route⟩ := Program.destination artifact.routes edge
  refine ⟨child,target,?_⟩
  have ok := child.allowed (Program.safe artifact.routes (List.mem_of_getElem? target)) route
  simp only [visit,Resident.back _ _ _ _ _ _ _ ok]
  exact resume_site g parents e child.dispatch saved route usable previous

end Vive.C.Resources.Threaded
