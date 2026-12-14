-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Suffix.Align

namespace Vive.Core.Reference.Library.PackedKey.Suffix
open Machine UTF8.Prefix Bytes.Lanes

def Step.put (b : Step) (s : State) (a : Pair) :=
  match b with
  | .half => {s with half:=a}
  | .full => {s with full:=a}
def Step.get (b : Step) (s : State) :=
  match b with
  | .half => s.half
  | .full => s.full
def Step.mark (b : Step) (r : Query) (s : State) := {b.get s with size:=word r.len.toUInt64}

variable {r : Query} {p : Checked} {q : CheckedProc}
  (x : Area r) (h : Bound x.layout q) (b : Step) (s : State) (v : UInt64)

include h in
theorem overlap (fine : b.width ≤ r.len) (small : r.len<8)
    (rest : ∀ s,Runs p r q x n (b.pc+9) (word (merge r b.layout)) s dst) :
    Runs p r q x (n+7) (b.pc+2) (word v) (b.put s (b.mark r s)) dst := by
  let start := r.len-b.width
  let hi := field r 0 b.layout
  let lo := field r start b.layout
  let front := forward hi start
  let a := b.mark r s
  let c := {a with length:=word r.len.toUInt64}
  let d := {c with start:=word start.toUInt64}
  let e := {d with hi:=word hi}
  let f := {e with shift:=word (8*start).toUInt64}
  let g := {f with front:=word front}
  let j := {g with lo:=word lo}
  let row (u : Pair) := x.fill (word v) (b.put s u)
  let k (i : Nat) := x.layout.slot (b.offset+i)
  let src := x.layout.src
  have size : runOp r.policy (row a) r.mem (.len (k 2) src)=.ok ⟨true,row c,r.mem⟩ := by
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;> rfl
  have at_ : runOp r.policy (row c) r.mem (.bin .sub (k 1) (.reg (k 2)) (.lit b.width.toUInt64))=
      .ok ⟨true,row d,r.mem⟩ := by
    have eq : start.toUInt64=r.len.toUInt64-b.width.toUInt64 := UInt64.ofNat_sub fine
    unfold d;rw [eq];obtain ⟨l,t⟩:=x;cases l <;> cases b <;> rfl
  have first : runOp r.policy (row d) r.mem (.byteLoad (k 3) src (.lit 0) b.layout)=.ok ⟨true,row e,r.mem⟩ := by
    have live : liveAt (row d) src = .ok (.byteView r.view) := by obtain ⟨l,t⟩:=x;cases l <;>rfl
    rw [read r b.layout (row d) 0 (by rw [Nat.zero_add];exact fine) live rfl]
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;> rfl
  have mul : runOp r.policy (row e) r.mem (.bin .mul (k 4) (.lit 8) (.reg (k 1)))=.ok ⟨true,row f,r.mem⟩ := by
    unfold f;rw [show (8*start).toUInt64=8*start.toUInt64 from UInt64.ofNat_mul ..]
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;> rfl
  have shl : runOp r.policy (row f) r.mem (.bin .shl (k 5) (.reg (k 3)) (.reg (k 4)))=.ok ⟨true,row g,r.mem⟩ := by
    unfold g front;rw [←shifted _ _ (by unfold start;omega)]
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;> rfl
  have second : runOp r.policy (row g) r.mem (.byteLoad (k 6) src (.reg (k 1)) b.layout)=.ok ⟨true,row j,r.mem⟩ := by
    have live : liveAt (row g) src = .ok (.byteView r.view) := by obtain ⟨l,t⟩:=x;cases l <;>rfl
    have pos : readArg (row g) (.reg (k 1))=.ok start.toUInt64 := by obtain ⟨l,t⟩:=x;cases l <;> cases b <;>rfl
    rw [read r b.layout (row g) start (by change r.len-b.width+b.width≤r.len;omega) live pos]
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;> rfl
  have join_ : runOp r.policy (row j) r.mem (.bin .bor (x.layout.slot 2) (.reg (k 5)) (.reg (k 6)))=
      .ok ⟨true,x.fill (word (merge r b.layout)) (b.put s j),r.mem⟩ := by
    obtain ⟨l,t⟩:=x;cases l <;> cases b <;> rfl
  have site := h.step b
  exact Returns.before (rest (b.put s j)) ((step (site 2 (by decide)) size).trans
    ((step (site 3 (by decide)) at_).trans ((step (site 4 (by decide)) first).trans
    ((step (site 5 (by decide)) mul).trans ((step (site 6 (by decide)) shl).trans
    ((step (site 7 (by decide)) second).trans (step (site 8 (by decide)) join_)))))))

end Vive.Core.Reference.Library.PackedKey.Suffix
