-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Scalar
import Vive.Core.Reference.FrameOccupancy.Scalar

/-!
# Reading a straight-line IEEE worker

The reader checks the operations and return sites from a worker's actual
entry, starting with carrier facts at each live input. The result records
the path and its operand rules. The source execution proof and the native
C validator share this same path.
-/

namespace Vive.Core.Reference.FloatingSequence
open FrameOccupancy.Composition (Facts ScalarInputs scalarPlace layout)

abbrev Action := Nat × ScalarInstr

/-- Every possible refusal goes to a failure return. The success path
    performs all remaining operations and terminates. -/
inductive Path (q : CheckedProc) (rs : List Record) : Nat → Facts → List Action → Prop where
  | done (site : q.code[pc]? = some (.ret true)) : Path q rs pc row []
  | step (site : q.code[pc]? = some (.step (.scalar dst op) yes no)) (fp : op.floating)
      (ready : ScalarInputs rs row op) (bound : dst < row.size)
      (fail : ScalarInstr.canTakeFailure op → q.code[no]? = some (.ret false))
      (next : Path q rs yes (row.set! dst (scalarPlace rs row op)) rest) :
      Path q rs pc row ((dst, op) :: rest)

private def failEdge? (q : CheckedProc) (op : ScalarInstr) (no : Nat) :
    Option (PLift (ScalarInstr.canTakeFailure op → q.code[no]? = some (.ret false))) :=
  if ref : ScalarInstr.canTakeFailure op then
    match q.code[no]? with
    | some (.ret false) => some ⟨fun _ => rfl⟩
    | _ => none
  else some ⟨fun h => (ref h).elim⟩

/-- Follow the success path and validate the failure exit wherever
    required. A cycle cannot form a finite path to a return. -/
def read (q : CheckedProc) (rs : List Record) :
    Nat → (pc : Nat) → (row : Facts) → Option {code // Path q rs pc row code}
  | 0, _, _ => none
  | n + 1, pc, row =>
    match site : q.code[pc]? with
    | some (.ret true) => some ⟨[], .done site⟩
    | some (.step (.scalar dst op) yes no) =>
      if h : op.floating ∧ ScalarInputs rs row op ∧ dst < row.size then do
        let fail ← failEdge? q op no
        let tail ← read q rs n yes (row.set! dst (scalarPlace rs row op))
        return ⟨_, .step site h.1 h.2.1 h.2.2 fail.down tail.property⟩
      else none
    | _ => none

/-- Only live input parameters supply facts at entry. -/
def entry (rs : List Record) (q : CheckedProc) : Facts :=
  let args := q.decl.args.toArray
  Array.ofFn fun i : Fin q.decl.slotCount => match args[i.val]? with
    | some a => if a.live then .data (layout rs a.ty) else .unknown
    | none => .unknown

structure Worker (rs : List Record) (q : CheckedProc) where
  actions : List Action
  path : Path q rs 0 (entry rs q) actions

def certify (rs : List Record) (q : CheckedProc) : Option (Worker rs q) := do
  let seen ← read q rs q.code.size 0 (entry rs q)
  return ⟨seen.val, seen.property⟩

end Vive.Core.Reference.FloatingSequence
