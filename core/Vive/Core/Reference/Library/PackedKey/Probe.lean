-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Read
import Vive.Core.Reference.Library.OwnerMap.Probe
import Vive.Core.Reference.Library.PackedKey.Policy

/-! The byte-query probe uses the packed resident's original owner
    and key count. Comparison ignores allocation identity. -/
namespace Vive.Core.Reference.Library.PackedKey.Probe
open Machine Adapter

abbrev Mode := ByteProbe.Mode
abbrev Pair := WordMap.Pair Key
abbrev Certificate (m : Mode) (p : Checked) (q : CheckedProc) :=
  ByteProbe.Certificate Key (Implementation Policy.equal p) m p q

def certify? [DecidableEq Instr] (m : Mode) (p : Checked) (q : CheckedProc) : Option (Certificate m p q) :=
  ByteProbe.certify? (Policy.equal? p) m p q

structure Input where
  r : Query
  table : OwnerMap.Table Key
  valid : OwnerMap.Table.Valid table
  sized : ∀ y∈table.entries, y.key.sized
  read : Pair → Value

namespace Input
variable (x : Input)
def owner := x.table.owner x.read
def view := Bytes.view x.r.view
def key := x.r.key
def search := OwnerMap.Table.search x.table x.key
def answer := x.search.get
def work := OwnerMap.Table.work x.table x.key

def probe : ByteProbe.Input Key where
  r := x.r
  table := x.table
  key := x.key
  policy := Policy.loan
  stored y := ContentKey.stored y.key
  extra y := [x.read y]
  accepts y := ContentKey.same y.key x.key
  agree _ := ContentKey.same_hash
  layout := x.valid.layout
  fit := OwnerMap.home_fit x.table.width x.key
  valid := x.valid.search x.key

def args := x.probe.args
def result := x.probe.result

theorem cost : x.r.group ≤ ContentKey.units x.key := x.r.complete_words
theorem fits : x.r.group ≤ x.work := by
  have n := x.cost
  dsimp only [work,OwnerMap.Table.work];omega
theorem live (y : Pair) : x.answer=some y ↔ y∈x.table.entries ∧ ContentKey.same y.key x.key :=
  OwnerMap.Table.hits x.valid
end Input

def spec (m : Mode) (x : Input) : Call :=
  ⟨x.args m,x.r.mem,x.r.policy,x.work,x.answer.isSome,x.result m x.search.cursor x.answer,x.r.mem⟩

def Certificate.price (c : Certificate m p q) (x : Input) :=
  c.equal.cert.cost.bound (ContentKey.units x.key)

private theorem votes (c : Certificate m p q) (x : Input) : ByteProbe.Votes x.probe c (c.price x) := by
  intro i y hit
  have sz := x.sized y ((x.table.member y).mpr ⟨i,hit⟩)
  let a : BytesMatch.Input := ⟨y.key,x.r,sz⟩
  have step_ : Returns p x.r.policy (c.equal.cert.cost.bound x.r.group)
      (frame c.equal.proc (x.probe.vote y none)) x.r.mem true
      (x.probe.vote y (word (ByteProbe.tag x.probe y))) x.r.mem := c.equal.cert.executes a
  exact step_.extend (c.equal.cert.cost.mono x.cost)

def Certificate.cost (c : Certificate m p q) : Cost := OwnerMap.Path.budget ⟨0,0⟩ c.equal.cert.cost 17
theorem Certificate.executes (c : Certificate m p q) (x : Input) : (spec m x).runs p q (c.cost.bound x.work) := by
  have v := votes c x
  have walk := OwnerMap.Path.walk (go:=x.probe.reaches m p q) (k:=x.key) x.valid (c.price x)
    (ByteProbe.passes x.probe c v) (ByteProbe.stop x.probe c v)
  have full := ByteProbe.probe x.probe c walk
  have bound := OwnerMap.Path.bound ⟨0,0⟩ c.equal.cert.cost 17 (ContentKey.units x.key)
    x.search.depth (x.table.collisions x.key x.search.depth)
  change _ ≤ c.cost.bound x.work at bound
  apply Returns.extend full
  change c.price x+10+OwnerMap.Path.spent x.table x.key (c.price x) x.search.depth+7 ≤ _
  unfold OwnerMap.Path.spent Certificate.price;omega

end Vive.Core.Reference.Library.PackedKey.Probe
