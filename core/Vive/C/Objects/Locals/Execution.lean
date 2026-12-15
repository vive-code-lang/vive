-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Parser
import Vive.C.Objects.Arrays.Execution

namespace Vive.C.Objects.Locals
open Machine (Slots Datum Loan Frame Bases Code)

def memberBytes (s : Slots) (owner off width : Nat) (raw : UInt64) : Option ByteArray := do
  let .inline data ← s[owner]?.join | none
  guard (off + width ≤ data.size)
  return memcpy (encode width raw) data 0 off width

/-- Reserve one scalar cell immediately after the worker variables
    for the named field. An unknown place never resolves to that cell. -/
def Member.address (x : Member) (vs : Machine.Vars) (p : Scalar.Place) :=
  if p = x.place then vs.length else (Machine.index vs p).getD (vs.length+1)

def Member.old (x : Member) (s : Slots) : Option Int := do
  let .inline data ← s[x.home.slot]?.join | none
  let width := x.rep.bits/8
  guard (x.home.offset + width ≤ data.size)
  return (Scalar.CType.fixed x.rep).convert (load data x.home.offset width).toNat

def Member.store (x : Member) (vs : Machine.Vars) (s : Slots) :=
  Scalar.put (Machine.project vs s) vs.length ⟨.fixed x.rep,x.old s,x.writing⟩

def Member.commit (x : Member) (vs : Machine.Vars) (s : Slots) (m : Memory) (out : Scalar.Exit) : Option Frame := do
  let slots := Machine.restore s out.store
  if x.writing then
    let n ← (out.store vs.length).bind Scalar.Cell.contents
    let bytes ← memberBytes slots x.home.slot x.home.offset (x.rep.bits/8) (Core.intWord n)
    write slots m x.home.slot (.inline bytes) out.label
  else return ⟨out.label,slots,m⟩

def Block.eval (vars : Machine.Vars) (s : Slots) (outer : List Slots) (base : Bases) (m : Memory) : Block → Option Frame
  | .sequence a => a.eval vars s outer base m
  | .integer x f => (f.exec (x.address vars) (x.store vars s)).bind (x.commit vars s m)
  | .flagField owner off val y => do write s m owner (.inline (← memberBytes s owner off 1 (if val then 1 else 0))) y
  | .flag dst val y => write s m dst (.number (if val then 1 else 0)) y
  | .build dst width ps y => do write s m dst (.inline (← assemble s ps (blank width))) y
  | .copy dst src width k y => do
    let value := match src.locate s outer 0 width with
      | some p => some (Locals.copy k p width)
      | none => src.readDescriptor s m k width
    write s m dst (← value) y
  | .borrow dst src width y => do write s m dst (.loan (← src.locate s outer 0 width)) y
  | .cell dst src idx count width y n => do
    let j ← (Machine.env vars s base).word idx
    if j.toNat ≥ count then n.map (fun label => ⟨label,s,m⟩) else write s m dst (.loan (← src.locate s outer (j.toNat*width) width)) y

theorem Block.heap {b : Block} (h : b.eval vars s outer base m = some f) : f.heap = m := by
  cases b with
  | sequence a => exact a.heap h
  | integer =>
    obtain ⟨_,_,done_⟩ := Option.bind_eq_some.mp h
    unfold Member.commit at done_
    dsimp only at done_
    split at done_ <;> try { cases done_; rfl }
    obtain ⟨_,_,data⟩ := Option.bind_eq_some.mp done_
    obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp data
    exact write_kept put
  | flag => exact write_kept h
  | copy | borrow | build | flagField =>
    obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp h
    exact write_kept put
  | cell =>
    obtain ⟨_,_,res⟩ := Option.bind_eq_some.mp h
    split at res
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp res
      rfl
    · obtain ⟨_,_,put⟩ := Option.bind_eq_some.mp res
      exact write_kept put

theorem copy_incoming (indirect : src.indirect) (source : s[src.slot]? = some (some (.descriptor v)))
    (one : v.length = 1) (region : m[v.region]? = some data)
    (room : v.start.toNat+src.offset+width ≤ data.size) :
    (Block.copy dst src width k y).eval vars s outer base m =
      write s m dst (copyAt k data (v.start.toNat+src.offset) width) y := by
  simp [Block.eval,Source.locate,Source.owner,Source.readDescriptor,source,indirect,region,one,room,guard]

end Vive.C.Objects.Locals
