-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Binary
import ViveProofs.Libraries.Authored.DequeProtocol.Reply

namespace ViveProofs.Libraries.Authored.Catalog.DequeSearch
open Vive.Core DequeKeys
variable (rs : List Record) (ty : Ty)

private def input := "A valid circular deque and a query with the declared structural key"
private def frame := "Retains both shared inputs and preserves memory"
def membership : Keyed.Model Query := fun _ r => Keyed.decides r.policy r.mem r.args (Member.found r)
def member := Keyed.make (rs := rs) (ty := ty) "DequeKeys.Member.found" input
  "Returns true exactly when the key stream of a logical resident equals the query" "total" frame membership fun p q => do
    let g ← Member.inspect rs p q ty
    return Keyed.worker g.search.witness.declared (Member.run g)

def position (side : Slices.Bounds.Side) : Keyed.Model Query := fun _ r =>
  ⟨r.args none,r.mem,r.policy,fun ok out m =>
    ∃ i, ok = true ∧ out = r.args (IndexedSort.reg i) ∧ m = r.mem ∧ Bounds.Answer r side i⟩
def bound (side : Slices.Bounds.Side) := Keyed.make (rs:=rs) (ty:=ty) "DequeKeys.Bounds.Answer" input
  (match side with
   | .lower => "Logical index in [0, length], separating keys < needle from keys ≥ needle on sorted input"
   | .upper => "Logical index in [0, length], separating keys ≤ needle from keys > needle on sorted input")
  "total" frame (position side) fun p q => do
    let g ← Bounds.named? side rs p q ty
    return Keyed.worker g.worker.witness.declared fun r => by
      obtain ⟨n,i,ran,answer⟩ := Bounds.Named.run side g r
      exact ⟨n,true,_,r.mem,ran,i,rfl,rfl,rfl,answer⟩

def lookup : Keyed.Model Query := fun _ r => ⟨Binary.args r none none,r.mem,r.policy,Binary.post r⟩
def binary := Keyed.make (rs:=rs) (ty:=ty) "DequeKeys.Binary.Answer" input
  "Lower bound and match bit, first equal logical index or insertion index on sorted input" "total" frame lookup fun p q => do
    let g ← Binary.inspect rs p q ty
    return Keyed.worker g.bound.worker.witness.declared (Binary.run g)

namespace Protocol
open DequeProtocol
private def step {I : Type} (name input success failure : String) (spec : I → Reference.Library.Adapter.Call)
    (read : (p : Checked) → (q : CheckedProc) → Option (Reference.Library.Adapter.Implementation spec p q)) :=
  rule ("DequeProtocol."++name) input success failure
    "Preserves the shared deque and memory. Transfers the role on success and retains it on refusal" "constant" spec read
private def domain := "A valid search interval in the shared circular deque"
def start := step "initial" "A valid circular deque"
  "Opens the first run, recording the second run's length" "total" DequeProtocol.initial begin?
def probe := step "Search.probe" domain
  "Lends the first resident after a wrap or the selected run's midpoint" "Refuses a completed scan"
  Search.probe probe?
def answer (part : Bool) := step "Reply.respond" "A pending deque comparison and a word reply"
  (if part then "Interprets nonzero as before the partition" else "Selects a run or narrows the search by order code")
  (if part then "total" else "Refuses order codes greater than two") (Reply.respond part) (respond? part)
def result := step "Search.result" domain "Returns the final logical position and match bit"
  "Refuses a scan with a remaining comparison" Search.result result?
end Protocol

def registry : Registry
  | "deque_contains",[ty] => some (member rs ty)
  | "deque_lower_bound",[ty] => some (bound rs ty .lower)
  | "deque_upper_bound",[ty] => some (bound rs ty .upper)
  | "deque_binary_search",[ty] => some (binary rs ty)
  | "deque_binary_search_by",[_] => some Protocol.start
  | "deque_search_probe",[_] => some Protocol.probe
  | "deque_search_answer",[_] => some (Protocol.answer false)
  | "deque_partition_answer",[_] => some (Protocol.answer true)
  | "deque_search_result",[_] => some Protocol.result
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.DequeSearch
