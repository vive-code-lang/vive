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

structure Takes (lookup : Lookup) (w : Worker) (t : Types) (back : Bool) where
  next : Child lookup
  form : Form w (take t next.worker.name)
  child : Into.Form next.worker t.inner (.take back)

def takes? (lookup : Lookup) (w : Worker) (t : Types) (back : Bool) : Option (Takes lookup w t back) := do
  let next ← Child.find lookup w "L1"
  let form ← (take t next.worker.name).certify w
  return ⟨next,form.down,(← Into.certify next.worker t.inner (.take back)).down⟩

structure Views (lookup : Lookup) (w : Worker) (t : Types) where
  see : Child lookup
  form : Form w (view t see.worker.name)
  child : Into.Form see.worker t.inner (.view t.innerRef t.cursorRef)

def views? (lookup : Lookup) (w : Worker) (t : Types) : Option (Views lookup w t) := do
  let see ← Child.find lookup w "L1"
  let form ← (view t see.worker.name).certify w
  return ⟨see,form.down,(← Into.certify see.worker t.inner (.view t.innerRef t.cursorRef)).down⟩

structure Finishes (lookup : Lookup) (w : Worker) (t : Types) where
  size : Child lookup
  recover : Child lookup
  fin : Child lookup
  plan : Finish.Plan
  form : Form w (finish t size.worker.name recover.worker.name)
  measure : Into.Form size.worker t.inner .count
  recovery : Into.Form recover.worker t.inner (.recover fin.worker.name)
  end_ : Finish.Form fin.worker plan
  type_ : plan.type_ = t.inner.element
  copies : plan.copy = t.inner.copy

def finishes? (lookup : Lookup) (w : Worker) (t : Types) : Option (Finishes lookup w t) := do
  let size ← Child.find lookup w "L1"
  let recover ← Child.find lookup w "L3"
  let fin ← Child.find lookup recover.worker "L1"
  let form ← (finish t size.worker.name recover.worker.name).certify w
  let count ← Into.certify size.worker t.inner .count
  let remaining ← Into.certify recover.worker t.inner (.recover fin.worker.name)
  let end_ ← Finish.certify fin.worker t.inner.element t.inner.copy
  return ⟨size,recover,fin,end_.val,form.down,count.down,remaining.down,end_.property.1,end_.property.2.1,end_.property.2.2⟩

structure Closes (lookup : Lookup) (w : Worker) (t : Types) (drop : Option String) where
  next : Child lookup
  finish : Child lookup
  form : Form w (close t next.worker.name finish.worker.name drop)
  takes : Takes lookup next.worker t false
  finishes : Finishes lookup finish.worker t

def closes? (lookup : Lookup) (w : Worker) (t : Types) (drop : Option String) : Option (Closes lookup w t drop) := do
  let next ← Child.find lookup w "L0"
  let finish ← Child.find lookup w "L3"
  let form ← (close t next.worker.name finish.worker.name drop).certify w
  return ⟨next,finish,form.down,← takes? lookup next.worker t false,← finishes? lookup finish.worker t⟩

end Drain
end Vive.C.Compaction
