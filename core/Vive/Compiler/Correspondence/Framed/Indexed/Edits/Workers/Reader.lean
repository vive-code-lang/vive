-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Primitive

/-! Follow the selected worker with the library’s symbolic frame
    reader. For each cell access the source path supplies the
    condition and the expected old and replacement values. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open Adapter (Payload)
open Adapter.Structured (live)

structure Case where
  keys : Path
  failed : Option Nat

def Case.spec (b : Case) := template b.failed [] b.keys
def Case.Given (b : Case) := {x : Input // Fits x.numbers b.failed b.keys x.storage}
def Case.env (b : Case) (x : b.Given) := x.val.env
abbrev Case.world (b : Case) := Adapter.World.structured b.env

theorem Case.described {b : Case} (x : b.Given) : Describes x.val x.val.storage b.keys b.spec := x.property.describes rfl

structure Found (b : Case) (s : Frame) (src : Nat) (arg : Arg) (holder : Access → Operand) where
  desc : Access
  slot : s.slot src = some (holder desc)
  index : s.number? arg = some desc.key
  checked : desc ∈ b.spec.accesses

def find? (b : Case) (s : Frame) (src : Nat) (arg : Arg) (holder : Access → Operand := Access.src) :
    Option (Found b s src arg holder) :=
  b.spec.accesses.attach.findSome? fun ⟨a,h⟩ =>
    if which : s.slot src = some (holder a) ∧ s.number? arg = some a.key then some ⟨a,which.1,which.2,h⟩ else none

variable {b : Case} {s : Frame}

theorem Found.valid (f : Found b s src arg holder) (x : b.Given) : f.desc.Describes x.val :=
  (Case.described x).accesses _ f.checked

theorem Found.slotValue (f : Found b s src arg holder) (x : b.Given) :
    liveAt ((b.world x).slots s) src = .ok ((holder f.desc).value x.val.env) :=
  live _ f.slot

theorem Found.position (f : Found b s src arg holder) (x : b.Given) :
    readArg ((b.world x).slots s) arg = .ok (x.val.env.number f.desc.key) :=
  Adapter.Env.arg _ f.index

theorem Access.vacancy (r : Access) (x : Input) :
    r.hole.value x.env = vacate (r.src.value x.env) (x.env.number r.key).toNat := by
  rw [Access.key,Input.position]
  rfl

def readerOp (b : Case) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect b.world op s m) :=
  match op with
  | .borrowCell dst src arg => do
    let f ← find? b s src arg
    match eq : f.desc.result with
    | none =>
      return ⟨false,s,m,fun x => by
        obtain ⟨store,miss⟩ := f.valid x
        simp only [eq] at miss
        dsimp only
        rw [store.borrow (f.slotValue x) (f.position x),miss]⟩
    | some cell =>
      return ⟨true,s.set! dst (.object (.ref cell.old)),m,fun x => by
        obtain ⟨store,get⟩ := f.valid x
        simp only [eq] at get
        dsimp only
        rw [store.borrow (f.slotValue x) (f.position x),get.1,Adapter.Env.put]
        rfl⟩
  | .exchange dst arg src => do
    let f ← find? b s dst arg
    match dense : f.desc.sparse, eq : f.desc.result with
    | true,_ => none
    | false,none =>
      match input : s.slot src with
      | none => none
      | some _ =>
        return ⟨false,s,m,fun x => by
          obtain ⟨store,miss⟩ := f.valid x
          rw [dense] at store
          simp only [eq] at miss
          dsimp only
          rw [store.exchange (f.slotValue x) (f.position x) (live x.val.env input),miss]⟩
    | false,some cell =>
      if h : s.slot src = some cell.item then
        let next := (s.set! dst cell.next.symbol).set! src cell.old.symbol
        return ⟨true,next,m,fun x => by
          obtain ⟨store,get⟩ := f.valid x
          rw [dense] at store
          simp only [eq] at get
          dsimp only
          rw [store.exchange (f.slotValue x) (f.position x) (live x.val.env h),get.1,get.2]
          simp only [next,Case.world,Adapter.World.structured,Adapter.Env.put,Payload.render]
          rfl⟩
      else none
  | .stake src arg dst => do
    let f ← find? b s src arg
    match sparse : f.desc.sparse, eq : f.desc.result with
    | false,_ => none
    | true,none =>
      return ⟨false,s,m,fun x => by
        obtain ⟨store,miss⟩ := f.valid x
        rw [sparse] at store
        simp only [eq] at miss
        dsimp only
        rw [store.take (f.slotValue x) (f.position x),miss]⟩
    | true,some cell =>
      let next := (s.set! src f.desc.hole.symbol).set! dst cell.old.symbol
      return ⟨true,next,m,fun x => by
        obtain ⟨store,get⟩ := f.valid x
        rw [sparse] at store
        simp only [eq] at get
        dsimp only
        rw [store.take (f.slotValue x) (f.position x),get.1,←Access.vacancy]
        simp only [next,Case.world,Adapter.World.structured,Adapter.Env.put,Payload.render]
        rfl⟩
  | .sput dst arg src => do
    let f ← find? b s dst arg Access.hole
    match eq : f.desc.result with
    | none => none
    | some cell =>
      if h : f.desc.sparse = true ∧ s.slot src = some cell.item then
        let next := (s.set! src .vacant).set! dst cell.next.symbol
        return ⟨true,next,m,fun x => by
          obtain ⟨store,get⟩ := f.valid x
          rw [h.1] at store
          simp only [eq] at get
          have slot := f.slotValue x
          rw [Access.vacancy] at slot
          dsimp only
          rw [store.put get.1 slot (f.position x) (live x.val.env h.2),get.2]
          simp only [next,Case.world,Adapter.World.structured,Adapter.Env.put,Payload.render]
          rfl⟩
      else none
  | other => Adapter.structured? b.env other s m

def Case.reader (b : Case) (p : Checked) : Adapter.Reader b.world p := {primitive := readerOp b}

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
