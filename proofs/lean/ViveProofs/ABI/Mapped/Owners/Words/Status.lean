-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Results
import Vive.Compiler.Rendered.Owners
import ViveProofs.ABI.Tuple.Observation

/-! A completion includes its packet and final ledger. The packet
and the entire final Reference memory transport together through
an optimization certificate. -/
namespace ViveProofs.ABI.Mapped.Owners.Words

open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Cells)
open Vive.C.Mapped.Owners (Allocator Ledger)
open Vive.C.Scalar (TupleAdapter TupleResult Destinations Store)
open Vive.Compiler.Rendered.Owners (Form Image)
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Schema)
open ABI.Mapped.Bodies (Holds)

open Vive.Compiler.Correspondence.Lexical (Packet)

def counts (m : Memory) : Counts := ⟨m.attempts,m.owners,m.released,m.held⟩

theorem reported (h : Paired book mem) : counted book = counts mem := by
  simp [counted,counts,h.attempts,h.owners,h.released,h.held]

def Answered (n k : Nat) (source : Result (Stop × Memory)) (packet : Option Packet) (stats : Counts) :=
  ∃ final, Tuple.Answered n k final source packet ∧ counts final = stats

inductive Agreement (style : Bool) (dst : Destinations) (caller : Store) (n k : Nat)
    (source : Result (Stop × Memory)) : Result_ → Prop where
  | running (exhausted : source = .error "value execution exhausted its instruction fuel") :
      Agreement style dst caller n k source (.running pt,book)
  | done (paid : Paired book final) (closed : Closed book)
      (match_ : Tuple.Behavior style dst caller n k final source output) :
      Agreement style dst caller n k source (output,book)

variable {src target : Result (Stop × Memory)} {style : Bool} {dst : Destinations} {caller : Store}
variable {n k : Nat} {r : Result_}

private theorem result_memory (p : Tuple.Behavior style dst caller n k m src answer)
    (out : src = .ok (stop,final)) : final = m := by
  cases p with
  | running h => rw [h] at out; cases out
  | refused h | returned h _ _ => exact (Prod.mk.inj (Except.ok.inj (out.symm.trans h))).2

theorem Agreement.packet_iff (agree : Agreement style dst caller n k src r) :
    Answered n k src packet stats ↔ Reply style k dst caller r packet stats := by
  cases agree with
  | running exhausted =>
    constructor
    · rintro ⟨m,⟨_,_,eq,_⟩,_⟩; rw [exhausted] at eq; cases eq
    · rintro ⟨answer,_⟩; obtain ⟨_,_,bad⟩ := answer.status; cases bad
  | done pair_ closed h =>
    constructor
    · rintro ⟨m,answer,eq⟩
      obtain ⟨b,s,src,has,words⟩ := answer
      have same := result_memory h src
      subst m
      exact ⟨h.packet_iff.mpr ⟨b,s,src,has,words⟩,(reported pair_).trans eq,closed⟩
    · rintro ⟨rep,eq,_⟩
      exact ⟨_,h.packet_iff.mp rep,(reported pair_).symm.trans eq⟩

theorem Agreement.rebase (h : Agreement style dst caller n k target r) (before : src = .ok (first,final))
    (after_ : target = .ok (last_,final))
    (seen : Vive.Compiler.Optimization.observed (n+k) first = Vive.Compiler.Optimization.observed (n+k) last_) :
    Agreement style dst caller n k src r := by
  cases h with
  | running eq => rw [eq] at after_; cases after_
  | done pair_ closed h => exact .done pair_ closed (h.rebase before after_ seen)

theorem Agreement.defined (h : Agreement style dst caller n k src r) : r.1 ≠ .undefined := by
  cases h with
  | running _ => intro bad; cases bad
  | done _ _ status => exact status.defined

end ViveProofs.ABI.Mapped.Owners.Words
