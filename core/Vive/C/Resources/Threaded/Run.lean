-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.System
import Vive.C.Resources.Threaded.Return
import Vive.C.Resources.Threaded.Index

/-! The recursive release machine. A suspended descriptor's counters
and data pointer determine the next return. The model keeps the
resident ancestors at their own addresses while the child executes. -/
namespace Vive.C.Resources.Threaded

abbrev Parents := Address → Option Resident
abbrev Origins := Nat → Payload → Address

structure Parent where
  parents : Parents
  addr : Address
  base : Address
  resident : Resident
  index : Nat

def Parent.memory (p : Parent) : Parents := fun key =>
  if p.addr = key then some (p.resident.pick p.index) else p.parents key

def Parent.root : Parent :=
  ⟨fun _ => none,.start none,.start none,⟨none,0,0,.dense⟩,0⟩

def incoming (g : Geometry) (root : Address) (ctx : Parent) : Option Site → Return
  | none => ⟨root,none,0⟩
  | some at_ => ⟨member g ctx.base at_.elem ctx.index at_.field,some ctx.addr,at_.ticket⟩

/-- An exit must resume the caller with the same frame, allocation, index and
    location in its element. The check is the definedness of the continuation. -/
def resumed (g : Geometry) (ctx : Parent) (t : Target) (out : Return) : Bool :=
  match t.site with
  | none => out.parent.isNone
  | some e => resume g ctx.memory t.stage.loop.dispatch e out == some ⟨ctx.addr,ctx.base,ctx.index,e.pc⟩

abbrev ValueResult := Payload × Trace

def Stage.run (body : Stage) (free : Retire) (next : Parent → Handler) (parents : Parents)
    (token : Return) (v : Payload) : Option (Return × ValueResult) := do
  let .storage store data := v | none
  guard (store.kind = body.loop.mode.kind)
  let base := Address.start store.pointer
  let entering := Resident.enter body.loop.mode store token.parent token.route
  let invoke := fun i => body.instructions.follow free (next ⟨parents,token.child,base,entering,i⟩)
  let (cells,trail_) ← indexed invoke 0 (entering.bits store.phase) data.toList
  let state := entering.pick 0
  let ret := state.leave token.child
  let (empty,alloc) ← state.finish free store base
  return (ret,.storage empty .nil,trail_ ++ [.storage alloc cells])

def call (s : System) (free : Retire) (g : Geometry) (roots : Origins) : Nat → Parent → Handler
  | 0,_ => absent
  | n+1,ctx => fun k v => do
    let dest ← s.target k
    let frame := incoming g (roots k v) ctx dest.site
    let (next,done) ← dest.stage.run free (call s free g roots n) ctx.memory frame v
    guard (resumed g ctx dest next)
    return done

end Vive.C.Resources.Threaded
