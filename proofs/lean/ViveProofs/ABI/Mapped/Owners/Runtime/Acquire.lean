-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Runtime.Supply

/-! The parsed owner helpers implement the allocation and release
model for both observation profiles. The external allocation
and free hooks provide valid storage and observable failures. -/
namespace ViveProofs.ABI.Mapped.Owners.Header

open Vive.C.Scalar (Expr Lookup truth)
open Vive.C.Mapped.Owners (Allocator Ledger Flavor Hook Buffer)
open Vive.C.Mapped.Owners.Runtime
open Renderer.Workers (WordVal word_cast)
variable {n : UInt64} {o p : Bool}

open Vive.C.Mapped.Owners (limit ask issue)
private def mode (k : Flavor) := k == .overwrite

private def staged (alloc : Allocator) (book : Ledger) (kind : Flavor) (n : Nat) :=
  let (ready,l) := ask alloc book kind n
  (if ready then some (Vive.C.Mapped.Owners.fresh kind l.created n) else none,l)

private theorem request (pos : n.toNat ≠ 0) (fits : n.toNat ≤ limit) :
    (Expected.request kind).perform alloc book (input n o p) = some (staged alloc book kind n.toNat) := by
  simp [Request.perform,Expected.request,length,width,pos,fits,guard,staged]

private theorem prepare (fits : n.toNat ≤ limit) :
    Expected.acquire.perform alloc book (input n (mode kind) false) =
      some (if n.toNat = 0 then (none,book) else staged alloc book kind n.toNat) := by
  unfold Acquire.perform
  simp only [Expected.acquire,nonempty,overwrite]
  by_cases empty : n.toNat = 0
  · simp [empty]
  · simp [empty]
    cases kind <;> exact request empty fits

private theorem buffer (book : Ledger) (kind : Flavor) (n : Nat) :
    publish book kind n (some (Vive.C.Mapped.Owners.fresh kind book.created n)) =
      some (some (Vive.C.Mapped.Owners.fresh kind book.created n),issue book n) := by
  simp [publish,Vive.C.Mapped.Owners.fresh]

theorem acquire (alloc : Allocator) (book : Ledger) (kind : Flavor) (n : UInt64) :
    Expected.acquire.run alloc book kind (mode kind) n = some (Vive.C.Mapped.Owners.allocate alloc book kind n) := by
  have large : flag (input n (mode kind) false) Expected.acquire.tooLarge = some (decide (limit < n.toNat)) := tooLarge
  have failure (data : Bool) : flag (input n (mode kind) data) Expected.acquire.failed =
    some (decide (n.toNat ≠ 0) && !data) := failed
  have size (data : Bool) : unsigned (input n (mode kind) data) Expected.acquire.length = some n.toNat := length
  simp only [Acquire.run,large,failure,size,Vive.C.Mapped.Owners.allocate,Vive.C.Mapped.Owners.create]
  by_cases over : limit < n.toNat
  · simp [over]
  have yes := prepare (alloc := alloc) (book := book) (kind := kind) (Nat.le_of_not_gt over)
  rw [yes]
  simp only [over,decide_false,↓reduceIte]
  by_cases empty : n.toNat = 0
  · simp [empty,ask,publish,Vive.C.Mapped.Owners.fresh]
  simp only [empty,↓reduceIte,staged]
  obtain ⟨ok,after_⟩ := ask alloc book kind n.toNat
  cases ok <;> simp [empty,buffer]

theorem release (book : Ledger) (b : Buffer) :
    Vive.C.Mapped.Owners.Runtime.drop Expected.release book b = some (.empty,Vive.C.Mapped.Owners.free book b) := by
  simp [Vive.C.Mapped.Owners.Runtime.drop,Expected.release,Action.execute,guard]

theorem linked (check : Checked observe header) : check.library.link = .specified := by
  rw [check.same]
  have same (f : Flavor) : (Expected.library observe).select f = mode f := by cases f <;> rfl
  have get : (fun alloc book kind n => (Expected.library observe).acquire.run alloc book kind
      ((Expected.library observe).select kind) n) = (fun alloc book kind n => some (Vive.C.Mapped.Owners.allocate alloc book kind n)) := by
    funext alloc book kind n
    rw [same]
    exact acquire alloc book kind n
  have from_ : (Expected.library observe).supply.run (Expected.library observe).copying = Vive.C.Mapped.Owners.fromWords := by
    funext alloc book n xs
    exact supply alloc book n xs
  have drop_ := funext fun book => funext fun b => release book b
  unfold Library.link Vive.C.Mapped.Owners.Helpers.specified
  rw [get,from_]
  change drop (Expected.library observe).release = _ at drop_
  rw [drop_]

/-- A zero-length owner is issued without an external allocation.
Positive sizes require a representable byte count and a grant. -/
def permits (alloc : Allocator) (book : Ledger) (kind : Hook) (n : UInt64) :=
  n.toNat ≤ limit ∧ (n.toNat = 0 ∨ alloc book kind n.toNat = true)
instance : Decidable (permits alloc book kind n) := by unfold permits; infer_instance

theorem issued (check : Checked observe header) (alloc : Allocator) (book : Ledger) (kind : Flavor) (n : UInt64) :
    (check.library.link.new alloc book kind n).map Prod.fst =
      some (if permits alloc book kind n then some (Vive.C.Mapped.Owners.fresh kind book.created n.toNat) else none) := by
  rw [linked check]
  unfold Vive.C.Mapped.Owners.Helpers.specified Vive.C.Mapped.Owners.allocate Vive.C.Mapped.Owners.create
  by_cases over : limit < n.toNat
  · simp [over,permits,Nat.not_le_of_gt over]
  have fit := Nat.le_of_not_gt over
  by_cases z : n.toNat = 0
  · simp [z,permits,ask]
  cases call : alloc book kind n.toNat <;> simp [permits,fit,z,ask,over,call]

theorem oversized (check : Checked observe header) (high : limit < n.toNat) (alloc : Allocator)
    (book : Ledger) (kind : Flavor) :
    check.library.link.new alloc book kind n = some (none,{book with attempts := book.attempts+1}) := by
  rw [linked check]
  simp [Vive.C.Mapped.Owners.Helpers.specified,Vive.C.Mapped.Owners.allocate,Vive.C.Mapped.Owners.create,high,Vive.C.Mapped.Owners.oversize]

theorem acquired_iff (check : Checked observe header) (alloc : Allocator) (book : Ledger)
    (kind : Flavor) (n : UInt64) (b : Buffer) :
    (∃ after_, check.library.link.new alloc book kind n = some (some b,after_)) ↔
      permits alloc book kind n ∧ b = Vive.C.Mapped.Owners.fresh kind book.created n.toNat := by
  have out := issued check alloc book kind n
  constructor
  · rintro ⟨_,ok⟩
    rw [ok] at out
    split at out
    · exact ⟨by assumption,Option.some.inj (Option.some.inj out)⟩
    · cases Option.some.inj out
  · rintro ⟨yes,rfl⟩
    rw [if_pos yes] at out
    obtain ⟨⟨_,l⟩,hit,flag⟩ := Option.map_eq_some'.mp out
    cases flag
    exact ⟨l,hit⟩

open Vive.C.Mapped.Owners (supplied fromWords create)

theorem copied_iff (check : Checked observe header) (alloc : Allocator) (book : Ledger) (n : UInt64) (xs : Array UInt64)
    (b : Buffer) :
    (∃ after_, check.library.link.from_ alloc book n xs = some (some b,after_)) ↔
      permits alloc book .copy n ∧ n.toNat ≤ xs.size ∧ b = supplied (xs.extract 0 n.toNat) book.created := by
  rw [linked check]
  unfold Vive.C.Mapped.Owners.Helpers.specified fromWords create
  by_cases over : limit < n.toNat
  · simp [over,permits,Nat.not_le.mpr over]
  have fit := Nat.le_of_not_gt over
  by_cases z : n.toNat = 0
  · simp [z,permits,ask]
    exact eq_comm
  by_cases enough : n.toNat ≤ xs.size
  · cases h : alloc book .copy n.toNat <;> simp [ask,z,h,over,fit,Nat.not_lt.mpr enough,permits,enough]
    exact eq_comm
  · cases h : alloc book .copy n.toNat <;> simp [ask,z,h,over,fit,Nat.lt_of_not_ge enough,permits,enough]

theorem source_skipped (check : Checked observe header) (skip : n.toNat = 0 ∨ ¬permits alloc book .copy n)
    (xs ys : Array UInt64) : check.library.link.from_ alloc book n xs = check.library.link.from_ alloc book n ys := by
  rw [linked check]
  unfold Vive.C.Mapped.Owners.Helpers.specified fromWords create
  by_cases z : n.toNat = 0
  · have e (x : Array UInt64) : x.extract 0 0 = #[] := Array.size_eq_zero_iff.mp (by simp)
    simp [z,ask,e]
  by_cases over : limit < n.toNat
  · simp [over]
  have denied : alloc book .copy n.toNat = false := by
    obtain _ | no := skip
    · contradiction
    · simpa [permits,Nat.le_of_not_gt over,z] using no
  simp [ask,z,over,denied]

end ViveProofs.ABI.Mapped.Owners.Header
