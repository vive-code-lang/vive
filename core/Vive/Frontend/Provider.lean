-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Header
import Vive.Identifier

/-! Resolve a provider's named effect and its optional wait flag
    against the physical arguments of its declaration. -/
namespace Vive.Frontend.Provider
open Vive.Core (Result Proc Slot)
open Vive.Core.Effects (Wait Provider)

def callback (resolve : Header.Resolve) (params : List String) (spec : String) : Result (String × List Vive.Core.Ty) := do
  let (name,args) ← Vive.Core.nameArg spec
  return (name,← args.mapM (resolve params))

def operand (slots : List Slot) (name : String) : Result (Nat × Slot) :=
  find 0 slots
where
  find : Nat → List Slot → Result (Nat × Slot)
    | _, [] => throw s!"unknown provider operand '{name}'"
    | i, s :: rest => if s.name == name then pure (i,s) else find (i+1) rest

def withSubject (spec : String) : Result (String × String) := do
  let [label,subject] := spec.splitOn "@" | throw "expected effect@input"
  unless label != "pure" && (label.splitOn ".").all (Identifier.valid ·) do throw s!"invalid effect '{label}'"
  return (label,subject)

def inputs (slots : List Slot) (subject : String) : Result ((Nat × Slot) × Option (Nat × Slot)) := do
  match subject.splitOn ":" with
  | [id] => pure (← operand slots id, none)
  | [id,flag] => pure (← operand slots id, some (← operand slots flag))
  | _ => throw "expected effect@slot or effect@slot:wait"

def checkIdentity (p : Proc) (kind : Wait) (target : Slot) : Result Unit := do
  if kind == .newLock || kind == .open then
    unless target.ty == .word && p.isFreshSuccessResult target do throw "creation requires a fresh word identity"
  else if kind != .unknown then
    unless target.live && target.ty == .word do throw "a protocol transition requires a live word identity"

def checkFlag (kind : Wait) (flag : Option (Nat × Slot)) : Result Unit := do
  if let some (_,s) := flag then
    unless (kind == .lock || kind == .send || kind == .receive) && s.live && s.ty == .word do
      throw "a wait mode requires a lock or channel operation and a live word"

def read (p : Proc) (nowait : Bool) (spec : String) : Result Provider := do
  if spec == "pure" then return ⟨"pure",none,.immediate,none⟩
  let (label,subject) ← withSubject spec
  let kind := Wait.parse label
  if nowait && kind != .unknown then throw "a protocol transition defines its own wait behavior"
  let ((slot,target),mode) ← inputs p.args subject
  checkIdentity p kind target
  checkFlag kind mode
  return ⟨label, some slot, if nowait then .immediate else kind, mode.map Prod.fst⟩

end Vive.Frontend.Provider
