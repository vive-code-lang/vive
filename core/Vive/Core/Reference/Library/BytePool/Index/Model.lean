-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Spelling.Key
import Vive.Core.Reference.Library.BytePool.Match
import Vive.Core.Reference.Library.ByteProbe.Match

namespace Vive.Core.Reference.Library.BytePool.Index
open Machine WordMap
abbrev Pair := WordMap.Pair Spelling

structure Request where
  r : PackedKey.Query
  pool : Pool
  t : Table Spelling
  valid : t.Valid
  stored : ∀ i y, t.at? i=some y → ∃ e, pool.entries[y.value.toNat]?=some e ∧
    e.within pool ∧ e.bytes pool=y.key.val

instance : Home.Select Spelling where
  read? p q := do
    let c ← Home.Select.read? (K:=UInt64) p q
    return ⟨fun fit k => c.runs fit k.raw⟩

namespace Request
variable (x : Request)
def key := Spelling.ofQuery x.r
def probe : ByteProbe.Input Spelling where
  r := x.r
  table := x.t
  key := x.key
  policy := some (.reference x.pool.record)
  stored y := .word y.value
  extra _ := []
  accepts := (x.t.search x.key).accepts
  agree _ h := congrArg KeyForm.hash (eq_of_beq h)
  layout := x.valid.layout
  fit := x.valid.origin_fit x.key
  valid := x.valid.search x.key

def result := x.t.get x.key
def ordinal (id : UInt64) : BytePool.Request := ⟨x.pool,x.probe.owner,id,x.r.mem,x.r.policy⟩
def payload := x.result.bind fun id => (x.ordinal id).row.map Entry.payload

theorem indexed : x.probe.answer=x.result.map (WordMap.Pair.mk x.key) := by
  exact (x.probe.valid.terminal).symm.trans (x.valid.terminal x.key)

theorem row {id : UInt64} (h : x.result=some id) : ∃ e, (x.ordinal id).row=some e ∧ e.within x.pool ∧
    e.bytes x.pool=x.key.val := by
  obtain ⟨i,hit⟩ := Table.present h
  exact x.stored i _ hit

end Request

abbrev Certificate (p : Checked) (q : CheckedProc) :=
  ByteProbe.Certificate Spelling (Adapter.Implementation Match.spec p) .borrow p q

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) :=
  ByteProbe.certify? (Match.certify? p) .borrow p q

def Certificate.price (c : Certificate p q) := c.equal.cert.cost.bound 0

theorem vote (x : Request) (c : Certificate p q) : ByteProbe.Votes x.probe c c.price := by
  intro i y hit
  obtain ⟨e,exists_,valid,text⟩ := x.stored i y hit
  let a : Match.Input := ⟨x.ordinal y.value,x.r.view,e,exists_,valid⟩
  have eq : a.same ↔ y.key=x.key := Spelling.resident a x.r rfl rfl _ text
  have tag : a.word_=ByteProbe.tag x.probe y := by
    unfold Match.Input.word_ ByteProbe.tag
    have yes : a.same=x.probe.accepts y := by
      apply Bool.eq_iff_iff.mpr
      change a.same ↔ decide (y.key=x.key)
      rw [decide_eq_true_eq];exact eq
    rw [yes]
  have ran := c.equal.cert.executes a
  unfold Adapter.Call.runs Match.spec at ran
  rw [tag] at ran
  exact ran

end Vive.Core.Reference.Library.BytePool.Index
