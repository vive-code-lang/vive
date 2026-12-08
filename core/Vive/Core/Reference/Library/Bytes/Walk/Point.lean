-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Prefix

namespace Vive.Core.Reference.Library.Bytes.Walk

/-- The loop has completed `i` iterations. Private slots are supplied
    by the previous path. The path tag selects one induction case. -/
structure Point (s : Option Path) where
  req : Request
  i : Nat
  saved : Slots
  reached : i ≤ req.completed
  branch : ∀ p, s = some p → req.path i = p

namespace Point

def start (r : Request) (saved : Slots) : Point none :=
  ⟨r,0,saved,Nat.zero_le _,by simp⟩

def step {i : Nat} (r : Request) (saved : Slots) (le : i ≤ r.completed) : Point (some (r.path i)) :=
  ⟨r,i,saved,le,fun _ => Option.some.inj⟩

theorem small {n : Nat} (h : n < 64) : n.toUInt64 ≤ 63 := by
  apply UInt64.le_iff_toNat_le.mpr
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))]
  change n ≤ 63
  omega

theorem repr {n : Nat} (h : n < 64) : n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))

variable {s : Option Path} (d : Point s)

def key := d.req.index d.i
def amount := d.req.value d.key
def mem := d.req.paint d.i
def after := d.req.paint (d.i+1)

theorem key_lt : d.key < 64 := d.req.capacity d.reached

theorem offset_lt : d.i < 64 := by
  have := d.key_lt
  unfold key Request.index at this
  omega

theorem amount_lt : d.amount ≤ 319 := by
  have := d.key_lt
  have := UInt8.toNat_lt (byte d.req.mem d.req.view d.key)
  unfold amount Request.value
  omega

theorem amount_repr : d.amount.toUInt64.toNat = d.amount :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt d.amount_lt (by decide))

def call : Visitor.Request .serial :=
  ⟨d.req.policy,d.mem,d.req.view.cell d.key,d.key.toUInt64,d.req.stop.val.toUInt64,d.req.refuse,d.req.external,
    fun _ => ⟨small d.key_lt,small d.req.stop.isLt⟩⟩

theorem candidate (hit : d.key < d.req.view.length) : d.call.next = d.amount.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [d.call.increment.1,d.amount_repr]
  change (byte (d.req.paint d.i) d.req.view d.key).toNat + d.key.toUInt64.toNat+1 = _
  rw [repr d.key_lt,show d.key = d.req.index d.i from rfl,d.req.untouched d.i d.reached hit]
  rfl

theorem store (hit : d.key < d.req.view.length) : d.call.probe.after = d.after := by
  change write _ (d.req.view.cell d.key) 0 d.call.next.toUInt8 = _
  rw [Access.write_cell,d.candidate hit]
  unfold after Request.paint
  simp [call,mem,amount,key,Visitor.Request.probe]

theorem match_ : d.call.avoid = d.req.stopAt d.i := by
  simp only [Visitor.Request.avoid,call,decide_true,Bool.true_and,Request.stopAt]
  have eq : (d.key.toUInt64 == d.req.stop.val.toUInt64) = (d.key == d.req.stop.val) := by
    apply Bool.eq_iff_iff.mpr
    simp [←UInt64.toNat_inj,repr d.key_lt,repr d.req.stop.isLt]
  rw [eq]; rfl

variable {p : Path}

theorem facts (v : Point (some p)) : v.req.Facts v.i p := by
  have rule := v.req.facts v.i
  rwa [v.branch _ rfl] at rule

theorem inside (v : Point (some p)) (loan : p.lends) : v.key < v.req.view.length := (v.facts.lends.mp loan).2

theorem visit (d : Point (some p)) (loan : p.lends) :
    d.call.answer = ⟨p.accepts,if p.writes then (if p = .stopped then 19 else d.amount.toUInt64) else 7,
      if p.writes then d.after else d.mem⟩ := by
  have live := d.inside loan
  have nonempty : d.call.view.length ≠ 0 := Nat.one_ne_zero
  have range : d.amount.toUInt64 ≤ 255 ↔ d.amount ≤ 255 := by
    rw [UInt64.le_iff_toNat_le,d.amount_repr]; rfl
  rw [Visitor.Request.answer,if_neg nonempty,d.candidate live,d.match_,d.store live]
  by_cases write : p.writes
  · have good := UInt64.not_lt.mpr (range.mpr (d.facts.writes.mp write).2)
    have stop : p = .stopped ↔ d.req.stopAt d.i := by simpa [write] using d.facts.stopped
    by_cases flag : d.req.stopAt d.i
    · have e := stop.mpr flag
      simp [flag,good,e,Path.accepts,Path.writes,Path.lends,Path.more]
    · have e := mt stop.mp flag
      simp [flag,good,e,write,Path.accepts]
  · have bad := UInt64.not_le.mp (fun h => write (d.facts.writes.mpr ⟨loan,range.mp h⟩))
    simp [bad,write,Path.accepts,call]

end Point
end Vive.Core.Reference.Library.Bytes.Walk
