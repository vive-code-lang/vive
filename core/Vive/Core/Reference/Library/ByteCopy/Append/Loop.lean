-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Append.Code
import Vive.Core.CopyBytes.Access
import Vive.Core.Reference.Primitive

namespace Vive.Core.Reference.Library.ByteCopy.Append
open Machine
variable {r : Request} {k : Bool}

def fetched (k : Bool) (r : Request) (i : Nat) := header k r i (loaded r i)
def narrowed (k : Bool) (r : Request) (i : Nat) := step_ k r i i (loaded r i) (some (.octet (r.byte i)))
def inserted (k : Bool) (r : Request) (i : Nat) := step_ k r (i+1) i (loaded r i)
local notation "mem" => Collection.Capacity.Result_.mem (Request.room r k)
local notation "op" => run_ k r

private theorem hasNext (inside : i ≤ r.n) :
    op (header k r i last) (.cmp .lt (.reg (index k)) (.reg (width k))) =
      .ok ⟨decide (i<r.n),header k r i last,mem⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt inside r.sized) r.sized]
  cases k <;> rfl

private theorem fetch (inside : i < r.n) :
    op (header k r i last) (.byteLoad (data k) 1 (.reg (index k)) .u8) =
      .ok ⟨true,fetched k r i,mem⟩ := by
  let s := header k r i last
  have idx : readArg s (.reg (index k)) = .ok i.toUInt64 := by cases k <;> rfl
  have src : readByteView s 1 = .ok r.view := by cases k <;> rfl
  have nat : i.toUInt64.toNat=i := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans inside r.sized)
  have fit : i.toUInt64.toNat + ByteLayout.u8.bytes ≤ r.view.length := by rw [nat]; exact inside
  have get : r.view.wordAt mem i .u8=(r.byte i).toUInt64 := by
    rw [Bytes.load_byte]; unfold Request.byte Bytes.byte
    rw [r.regions]
  change runOp _ s _ _ = _
  rw [EqualFields.run_field src idx fit,nat,get]
  cases k <;> rfl

private theorem castByte : op (fetched k r i) (convert (cell k) (data k)) = .ok ⟨true,narrowed k r i,mem⟩ := by
  have rd : liveAt (fetched k r i) (data k) = .ok (.word (r.byte i).toUInt64) := by cases k <;> rfl
  rw [run_,converted _ rd]
  cases k <;> rfl

private theorem place (ok : (r.room k).ok) (inside : i<r.n) :
    op (narrowed k r i) (.put 0 (cell k)) = .ok ⟨true,inserted k r i,mem⟩ := by
  let s := narrowed k r i
  have root : liveAt s 0 = .ok (.buffer (r.room k).cap (r.items i)) := by cases k <;> rfl
  have b : liveAt s (cell k) = .ok (.octet (r.byte i)) := by cases k <;> rfl
  have room : (r.items i).size < (r.room k).cap := by
    have h := r.granted ok
    simp only [Request.items,Array.size_append,extent]
    omega
  change runOp _ s _ _ = _
  rw [put_at root b,if_pos room,←Request.next]
  cases k <;> rfl

private theorem bump : op (inserted k r i) (.bin .add (index k) (.reg (index k)) (.lit 1)) =
    .ok ⟨true,header k r (i+1) (loaded r i),mem⟩ := by
  unfold header step_
  rw [show (i+1).toUInt64 = i.toUInt64 + 1 by simp]
  cases k <;> rfl

variable {p : Checked} {q : CheckedProc} {name : String}
local notation "go" => run p r.policy q mem

private theorem Shape.round (h : Shape q k name) (ok : (r.room k).ok) (lt : i<r.n) :
    go (fuel+6) (enter k+2) (header k r i last) =
      go fuel (enter k+2) (header k r (i+1) (loaded r i)) := by
  rw [step (h.here 2) (hasNext (Nat.le_of_lt lt)),decide_eq_true lt,if_pos rfl,
    step (h.here 3) (fetch lt),if_pos rfl,step (h.here 4) castByte,if_pos rfl,
    step (h.here 5) (place ok lt),if_pos rfl,step (h.here 6) bump,if_pos rfl,jump (h.here 7)]

private theorem Shape.walk (h : Shape q k name) (ok : (r.room k).ok) (sum : i+d = r.n) :
    Returns p r.policy (6*d+2) ⟨q,enter k+2,header k r i last⟩ mem true
      (r.args (r.room k).cap (r.items r.n)) mem := by
  induction d generalizing i last with
  | zero =>
    have eq : i=r.n := by omega
    subst i
    have done := hasNext (r:=r) (k:=k) (last:=last) (Nat.le_refl r.n)
    rw [decide_eq_false (Nat.lt_irrefl _)] at done
    refine ⟨_,(step (h.here 2) done).trans (ret (h.here 8)),?_⟩
    cases k <;> rfl
  | succ d ih =>
    have more : i < r.n := by omega
    have tail := ih (i:=i+1) (last:=loaded r i) (by omega)
    exact (tail.before (h.round ok more)).extend (by omega)

theorem Shape.run (h : Shape q k name) (ok : (r.room k).ok) :
    Returns p r.policy (6*r.n+4) ⟨q,enter k,ready k r⟩ mem true
      (r.args (r.room k).cap (r.items r.n)) mem := by
  let s := slots k r r.live (word r.n.toUInt64) none none none
  have len : run_ k r (ready k r) (.len (width k) 1) = .ok ⟨true,s,mem⟩ := by cases k <;> rfl
  have zero : run_ k r s (.set (index k) (.lit 0)) = .ok ⟨true,header k r 0 none,mem⟩ := by
    simp only [header,step_,r.empty]
    cases k <;> rfl
  have tail := h.walk (p:=p) (d:=r.n) (i:=0) (last:=none) ok (Nat.zero_add r.n)
  exact (tail.before (step (h.here 1) zero)).before (step (h.here 0) len)
end Vive.Core.Reference.Library.ByteCopy.Append
