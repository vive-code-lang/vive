-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Visitor.Reader

/-! Functional specification of the authored serial byte walk. Each
    candidate is computed from the original byte at its logical index.
    The first interruption determines the returned result and the
    length of the edited prefix. -/
namespace Vive.Core.Reference.Library.Bytes.Walk

structure Request where
  policy : RunPolicy
  mem : Memory
  view : ByteView
  first : Fin 64
  count : Fin 64
  stop : Fin 64
  refuse : Bool
  flow : Fin 3
  guard : Fin 16
  extent : view.length < 64
  valid : Interleaving.valid mem view
  external : view.external

inductive Path where
  | done | bounds | width | stopped | trap | checked | next
  deriving DecidableEq, Repr

namespace Path

def more (p : Path) := p != .done
def lends (p : Path) := p.more && p != .bounds
def writes (p : Path) := p.lends && p != .width
def accepts (p : Path) := p.writes && p != .stopped
def casts (p : Path) := p == .trap || p == .checked
def continues (p : Path) := p == .next || p == .checked

def all : List Path := [.done,.bounds,.width,.stopped,.trap,.checked,.next]
theorem covers (p : Path) : p ∈ all := by cases p <;> decide

end Path

namespace Request
variable (r : Request)

def index (i : Nat) := r.first.val + i
def value (j : Nat) := (byte r.mem r.view j).toNat + j + 1
def stopAt (i : Nat) := r.refuse && (r.index i == r.stop.val)

def path (i : Nat) : Path :=
  if i ≥ r.count.val then .done
  else if r.index i ≥ r.view.length then .bounds
  else if r.value (r.index i) > 255 then .width
  else if r.stopAt i then .stopped
  else if r.flow.val = 2 then (if r.guard.val > 2 then .trap else .checked)
  else .next

structure Facts (i : Nat) (s : Path) : Prop where
  more : s.more ↔ i < r.count.val
  lends : s.lends ↔ s.more ∧ r.index i < r.view.length
  writes : s.writes ↔ s.lends ∧ r.value (r.index i) ≤ 255
  stopped : s = .stopped ↔ s.writes ∧ r.stopAt i
  casts : s.casts ↔ s.accepts ∧ r.flow.val = 2
  trap : s = .trap ↔ s.casts ∧ r.guard.val > 2

theorem facts (i : Nat) : r.Facts i (r.path i) := by
  unfold path
  repeat' split
  all_goals constructor <;>
    simp_all [Path.more,Path.lends,Path.writes,Path.accepts,Path.casts] <;> omega

def boundary (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if (r.path i).continues then boundary (i+1) n else i

/-- Number of uninterrupted iterations. The last attempted iteration
    may perform a store and then fail. -/
def completed := r.boundary 0 r.count.val
def reason := r.path r.completed
def borrowed := r.completed + (if r.reason.lends then 1 else 0)
def written := r.completed + (if r.reason.writes then 1 else 0)

def paint (n : Nat) : Memory := match n with
  | 0 => r.mem
  | i+1 => write (paint i) r.view (r.index i) (r.value (r.index i)).toUInt8

def contents (n j : Nat) :=
  if r.first.val ≤ j ∧ j < r.index n then (r.value j).toUInt8 else byte r.mem r.view j

def final := r.paint r.written

def fields (tag result : Option Value) : Slots :=
  #[Bytes.view r.view,word r.first.val.toUInt64,word r.count.val.toUInt64,word r.stop.val.toUInt64,
    word (if r.refuse then 1 else 0),word r.flow.val.toUInt64,word r.guard.val.toUInt64,tag,result]

def slots (answer : Option (Except UInt64 UInt64)) : Slots :=
  match answer with
  | none => r.fields none none
  | some (.error val) => r.fields (word 1) (word val)
  | some (.ok val) => r.fields (word 0) (word val)

def answer : Path → Option (Except UInt64 UInt64)
  | .trap => none
  | .bounds | .width => some (.error 7)
  | .stopped => some (.error 19)
  | _ => some (.ok r.count.val.toUInt64)

def result := r.answer r.reason
def args := r.slots none
def out := r.slots r.result

def call : Adapter.Call := ⟨r.args,r.mem,r.policy,r.completed,r.result.isSome,r.out,r.final⟩

end Request
end Vive.Core.Reference.Library.Bytes.Walk
