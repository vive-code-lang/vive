-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Transfer.Cursor
import Vive.Core.Reference.Library.Adapter.Landing

/-! Inspect a library worker that hands one request to a provider,
    optionally retrying until accepted. A fresh set of symbols describes
    the reply. Private live slots retain their actual values. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter
variable {I W V : Type} {e : World I W V}

structure End (W V : Type) where
  reply : Template W V
  ok : Bool
  outputs : Template W V
  final : Nat := 0

structure Spec (W V : Type) where
  inputs : Template W V
  symbol : String
  request : Template W V
  retry : Bool
  after : Bool → End W V
  initial : Nat := 0
  atRequest : Nat := 0

/-- Preserve vacancy and capture every other slot as a private local.
    The reply profile can then use a fresh interpretation of the keys. -/
def retained (s : Template W V) : Template W V :=
  Array.ofFn fun i : Fin s.size => match s[i.val] with
    | .vacant => .vacant
    | _ => .saved i.val

theorem retained_eq {a b : Env W V} (h : b.saved = a.slots s) : b.slots (retained s) = a.slots s := by
  apply Array.ext
  · simp [Env.slots,retained]
  intro i _ hj
  have lt : i < s.size := by simpa [Env.slots] using hj
  simp only [Env.slots,retained,Array.getElem_map,Array.getElem_ofFn]
  cases hit : s[i] <;> simp [Env.value,h,Env.read,getElem!_pos s i lt,hit]

abbrev Next (e : World I W V) (p : Checked) (q : CheckedProc) (cells : Template W V)
    (args : List Nat) (yes no : Nat) (spec : Spec W V) (ok : Bool) :=
  let reply := spec.after ok
  Completion e p (site e q (if ok then yes else no) ((retained cells).restore args reply.reply))
    0 reply.ok reply.outputs reply.final

structure Body (e : World I W V) (p : Checked) (q : CheckedProc) (spec : Spec W V) where
  pc : Nat
  start : Cursor e p q (entry e q spec.inputs) spec.initial pc
  name : String
  callee : CheckedProc
  types : List Ty
  yes : Nat
  no : Nat
  args : List Nat
  here : q.code[pc]? = some (.step (.call name types args []) yes no)
  found : Machine.findProc p name = .ok callee
  external_ : callee.decl.nativeLeaf = some (.external spec.symbol)
  operands : start.out.gather args = spec.request
  memory : start.final = spec.atRequest
  loop : spec.retry → no = pc ∧ start.out.restore args spec.request = start.out
  arity : ∀ ok, (spec.after ok).outputs.size = q.decl.args.length
  resume_ : ∀ (ok : Bool), (spec.retry → ok) → Next e p q start.out args yes no spec ok

private def both? {α : Bool → Type} (retry : Bool) (read : (b : Bool) → Option (α b)) :
    Option (∀ (b : Bool), (retry → b) → α b) := do
  let yes ← read true
  if h : retry then
    return fun _ hb => (hb h).symm ▸ yes
  let no ← read false
  return fun | true,_ => yes | false,_ => no

private instance (leaf : Option NativeLeaf) (s : String) : Decidable (leaf = some (.external s)) := by
  cases leaf with
  | none => exact isFalse (by simp)
  | some x =>
    cases x with
    | external t => exact decidable_of_iff (t = s) (by simp)
    | _ => exact isFalse (by simp)

private def target? (p : Checked) (symbol : String) : Instr → Bool
  | .step (.call name ..) .. => (p.findProc? name).any (·.decl.foreignSymbol == some symbol)
  | _ => false

def inspect? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc) (spec : Spec W V) :
    Option (Body e p q spec) := do
  guard (q.decl.args.length == spec.inputs.size)
  let pc ← q.code.toList.findIdx? (target? p spec.symbol)
  let start ← Cursor.seek? r q spec.inputs pc spec.initial
  match here : q.code[pc]? with
  | some (.step (.call name types args []) yes no) =>
    match found : Machine.findProc p name with
    | .error _ => none
    | .ok callee =>
      if h : callee.decl.nativeLeaf = some (.external spec.symbol) ∧
          start.out.gather args = spec.request ∧ start.final = spec.atRequest ∧
          (spec.retry → no = pc ∧ start.out.restore args spec.request = start.out) ∧
          (∀ ok, (spec.after ok).outputs.size = q.decl.args.length) then
        let resume_ ← both? (α := Next e p q start.out args yes no spec) spec.retry fun ok => do
          let reply := spec.after ok
          let path ← r.from? q (if ok then yes else no) ((retained start.out).restore args reply.reply) 0
          path.finish? reply.ok reply.outputs reply.final
        return ⟨pc,start,name,callee,types,yes,no,args,here,found,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,resume_⟩
      none
  | _ => none

end Vive.Core.Reference.Library.Transfer
