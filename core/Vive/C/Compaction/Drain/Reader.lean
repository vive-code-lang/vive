-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Profiles

/-! Find every helper from the actual parsed invocation and certify its
complete body in the same lookup. -/
namespace Vive.C.Compaction

def Worker.target (w : Worker) (pc : String) :=
  match w.fetch pc with
  | some (.invoke name ..) | some (.apply_ name ..) => some name
  | _ => none

structure Child (lookup : Lookup) where
  worker : Worker
  found : lookup worker.name = some worker

def Child.find (lookup : Lookup) (caller : Worker) (pc : String) : Option (Child lookup) := do
  let name ← caller.target pc
  match h : lookup name with
  | none => none
  | some w => if ok : w.name = name then some ⟨w,by rwa [ok]⟩ else none

def Rearrange.rotation? (lookup : Lookup) (w : Worker) (e : Rearrange.Exchange) : Option (Rearrange.Rotation lookup w e) := do
  let child ← Child.find lookup w "L6"
  let rot ← (Rearrange.rotate child.worker.name).certify w
  let rev ← (Rearrange.reverse e).certify child.worker
  return ⟨child.worker,rot.down,child.found,rev.down⟩

namespace Drain

structure Begins (lookup : Lookup) (w : Worker) (t : Types) (e : Rearrange.Exchange) where
  rot : Child lookup
  form : Form w (begin_ t rot.worker.name)
  child : Rearrange.Rotation lookup rot.worker e

def begins? (lookup : Lookup) (w : Worker) (t : Types) (e : Rearrange.Exchange) : Option (Begins lookup w t e) := do
  let rot ← Child.find lookup w "L1"
  let form ← (begin_ t rot.worker.name).certify w
  return ⟨rot,form.down,← Rearrange.rotation? lookup rot.worker e⟩

structure Closes (lookup : Lookup) (w : Worker) (t : Types) (drop : Option String) where
  next : Child lookup
  finish : Child lookup
  form : Form w (close t next.worker.name finish.worker.name drop)
  takes : Into.Form next.worker t.cursor (.take false)
  finishes : Form finish.worker (Drain.finish t)

def closes? (lookup : Lookup) (w : Worker) (t : Types) (drop : Option String) : Option (Closes lookup w t drop) := do
  let next ← Child.find lookup w "L0"
  let finish ← Child.find lookup w "L3"
  let form ← (close t next.worker.name finish.worker.name drop).certify w
  let takes ← Into.certify next.worker t.cursor (.take false)
  let ends ← (Drain.finish t).certify finish.worker
  return ⟨next,finish,form.down,takes.down,ends.down⟩

structure Discards (lookup : Lookup) (w : Worker) (t : Types) (drop : Option String) (buffer : String) where
  child : Child lookup
  form : Form w (discardAll t child.worker.name buffer)
  close : Closes lookup child.worker t drop

end Drain
end Vive.C.Compaction
