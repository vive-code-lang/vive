-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Environment
import Vive.C.Sync.Lock.Typed.Completion
import Vive.C.Sync.Lock.Public

/-! Relate the actual typed caller, issued worker and public export for the same configuration. A common payload transcript determines the typed provider replies and the physical descriptor operations. The ordinary environment shares all its decisions directly, and a supplied physical retry path induces a compatible source policy and driver. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}


variable {q : Core.CheckedProc} {o : Choices} {actor : Nat} {w : World} {h : Host}

structure Checked (p : Core.Checked) (q : Core.CheckedProc) (name : String) (cfg : Config) where
  proc : Ref p
  rootName : proc.val = name
  selected : proc.body = q
  plan : Plan proc cfg

def select {name : String} (found : p.findProc? name = some q) (cfg : Config) : Option (Checked p q name cfg) := do
  guard (q.decl.args.length == input.size)
  let proc : Ref p := ⟨name,by simp only [found,Option.isSome_some]⟩
  if valid : Plan proc cfg then some ⟨proc,rfl,Option.some.inj (proc.found.symm.trans found),valid⟩ else none

def Corresponds (lib : Installed text) (src : Services) (p : Core.Checked) (q : Core.CheckedProc)
    (policy : Core.RunPolicy) (opt : Options) (banks : Array System.Row) (admit : Permit) (clock : Clock) (w : World)
    (h : Host) (n : UInt64) (v : Values UInt64) (k : PathKind) (physical : Heap) (service : Service) (header : String)
    (project : Option UInt64 → List (Event UInt64) → List Effect → Prop) :=
  let trace := messages v k
  let calls := trace.map (Message.physical v)
  Receipt lib src p q policy opt banks admit clock w h n (v.answer k) trace ∧
    ∃ es, Lock.Issued header text service 0 physical calls physical es ∧ project (v.answer k) calls es

def exported (u : TranslationUnit) (pub header text : String) (n : UInt64) (old : Option UInt64)
    (service : Service) (physical : Heap) (fuel : Nat) (val : Option UInt64) (calls : List (Event UInt64)) (es : List Effect) :=
  invoke u pub header text n old service physical fuel = some ⟨Native.published old val,calls,physical,es⟩

def lowered (u : TranslationUnit) (sym header text : String) (n : UInt64)
    (service : Service) (physical : Heap) (fuel : Nat) (val : Option UInt64) (calls : List (Event UInt64)) (es : List Effect) :=
  execute (program u) sym header text modes (args n) service physical fuel = some ⟨returned n val,calls,physical,es⟩

variable {store : Heap} {ids : Keys} {k : PathKind} {service : Service} {n arg : UInt64} {policy : Core.RunPolicy} {fuel : Nat}
variable (typed : Checked p q name cfg) (engine : Installed text) (runtime : Library header text)
  (loc : Ready store ids k) (supply_ : offers store actor service 0 ((values cfg n ids).events k))
  (same : Reads engine (values cfg n ids) service e h 0 (messages (values cfg n ids) k))
  (alloc : Allocator service policy w.memory) (names : FreshKeys store h.heap)
  (cost : ((values cfg n ids).events k).length ≤ fuel)

include typed loc supply_ same alloc names in
theorem Checked.source : Receipt engine e p q policy opt banks admit clock w h n
    ((values cfg n ids).answer k) (messages (values cfg n ids) k) := by
  have hsrc := typed.plan.returns (opt := opt) (banks := banks) (admit := admit)
    (fit supply_ loc alloc names) (same.provides names (by rw [physical]; exact supply_)) clock
  rw [typed.selected] at hsrc
  exact hsrc

include typed runtime loc supply_ same alloc names cost in
theorem Checked.worker (image : Lock.Plan (program u) sym cfg) :
    Corresponds engine e p q policy opt banks admit clock w h n (values cfg n ids) k store service header
      (lowered u sym header text n service store fuel) := by
  refine ⟨typed.source engine loc supply_ same alloc names,?_⟩
  rw [physical]
  exact image.completes runtime loc supply_ cost

include typed runtime loc supply_ same alloc names cost in
theorem Checked.agrees (image : Image u pub sym cfg) :
    Corresponds engine e p q policy opt banks admit clock w h n (values cfg n ids) k store service header
      (exported u pub header text n old service store fuel) := by
  refine ⟨typed.source engine loc supply_ same alloc names,?_⟩
  rw [physical]
  exact image.completes runtime loc supply_ cost

include typed runtime loc supply_ names cost in
theorem Checked.realizes (image : Image u pub sym cfg) :
    Corresponds engine (decisions (values cfg n ids) service k h) p q (sourcePolicy service w.memory) opt banks admit clock w h n
      (values cfg n ids) k store service header (exported u pub header text n old service store fuel) :=
  typed.agrees engine runtime loc supply_ reads (Core.Native.ObjectC.Buffers.available ..) names cost image

include typed runtime names in
theorem Checked.ordinary (image : Image u pub sym cfg) (valid : o.valid store) (funds : Allocator o.usual policy_ w.memory) :
    Corresponds engine (usual o) p q policy_ opt banks admit clock w h arg (values cfg arg o.keys) o.path store o.usual header
      (exported u pub header text arg old o.usual store 15) :=
  typed.agrees engine runtime (Choices.ready valid) (Choices.supplied valid) (reads_usual o) funds names (Choices.limit o) image

end Vive.C.Sync.Lock.Typed
