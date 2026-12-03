-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Wiring

/-! A return identifies every current nonroot role. The root accompanies
both exits. A named word output takes a supplied literal or moves a live
word into its destination. All public roles, including the inactive
ones, have the specified raw value in their physical slot. -/
namespace Vive.Compiler.Correspondence.Operation
open Core Marked
open Surface.Operations (Signature)
open Surface (Token)

def Wraps (sig : Signature) (s : State) (ok : Bool) :=
  (∀ r ∈ sig.roles.toList,
    let k := shape sig.root r
    let cell := s.get r.name k
    cell.shape = k ∧ cell.live = r.live ok) ∧
  ∀ role ∈ s.active, role ∈ named sig

instance (sig : Signature) (s : State) (ok : Bool) : Decidable (Wraps sig s ok) := by
  unfold Wraps
  infer_instance

structure Final (c : Client) where
  state : State
  edge : Bool
  complete : Wraps c.frame state edge

def Final.roles (f : Final c) := wires c.frame c.frame.root f.state (named c.frame)
def Final.outputs (f : Final c) := f.roles.map Wire.argument

theorem Final.published (f : Final c) (raw : Fits env f.outputs out) (role : w ∈ f.roles) :
    out[w.position]! = w.cell.value.value env := raw w.argument (List.mem_map.mpr ⟨_,role,rfl⟩)

def finish (c : Client) (s : State) (bit : Bool) : Result (Final c) :=
  if valid : Wraps c.frame s bit then pure ⟨s,bit,valid⟩ else throw "public return roles differ"

private def move (s : State) (target source : Token) : Result State := do
  if (s.read target.text).any (·.live) then throw "occupied result destination"
  if let some n := source.text.toNat? then
    unless n < 2^64 do throw "result exceeds the word domain"
    return s.set target.text (.word (.literal n.toUInt64))
  let word ← s.require source.text
  unless word.shape.ty == "word" do throw "named result requires one word"
  return (s.erase source.text).set target.text word

def relocate (s : State) (ok : Bool) (names : Array (Option Token × Token)) : Result State := do
  let mut state := s
  for (dest,v) in names do
    if let some target := dest then
      unless ok do throw "named result on a refusal"
      state ← move state target v
    else discard <| state.require v.text
  return state

def returned (args : Array (Option Token × Token)) :=
  args.toList.map fun (dest,v) => (dest.getD v).text

def Accounts (root : String) (s : State) (names : List String) :=
  (root :: names).Nodup ∧ (root :: names).Perm s.active

instance (root : String) (s : State) (ns : List String) : Decidable (Accounts root s ns) := by
  unfold Accounts
  infer_instance

def publish (c : Client) (s : State) (ok : Bool) (names : Array (Option Token × Token)) : Result (Final c) := do
  let state ← relocate s ok names
  if Accounts c.frame.root state (returned names) then finish c state ok
  else throw "return must list every live nonroot role exactly once"

theorem publish_complete (success : publish c s ok names = .ok final) :
    relocate s ok names = .ok final.state ∧ final.edge = ok ∧
      (c.frame.root :: returned names).Nodup ∧ (c.frame.root :: returned names).Perm final.state.active := by
  obtain ⟨state,moved,done⟩ := Result.bind_ok success
  split at done <;> try contradiction
  rename_i accounts
  unfold finish at done
  split at done <;> try contradiction
  cases done
  exact ⟨moved,rfl,accounts⟩

end Vive.Compiler.Correspondence.Operation
