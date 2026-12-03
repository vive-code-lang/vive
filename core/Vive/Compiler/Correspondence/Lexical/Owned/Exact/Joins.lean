-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Preparation

/-!
# Joining lexical protocols

At a handoff between successive matches the current values of the
formal inputs become the inputs of the next piece, in their declared
positions. A completed piece starts a fresh phase, whose entry
values are checked at the join. This allows one proof of the tail
to serve every earlier branch reaching it.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

namespace Joins

def named (n : Nat) (xs : List Binding) :=
  (List.range n).map fun i => ((xs.find? (·.slot == i)).map (·.value)).getD .vacant

def follow (n : Nat) (later : Protocol) : Protocol → Protocol
  | .call t bs next => .call t bs fun b => follow n later (next b)
  | .test t next => .test t fun b => follow n later (next b)
  | .again bs => .enter ⟨named n bs,[]⟩ (fun _ => later)
  | .enter .. => .unsupported "requires a direct match before a join"
  | other => other

def sequence (n : Nat) : List Protocol → Protocol
  | [] => .unsupported "missing final piece"
  | [part] => part
  | part :: next :: parts => follow n (sequence n (next :: parts)) part

/-- The validator cuts at the first phase entry. Its bindings must
materialize the specified layout before the next piece starts. -/
def cut (dest : List Placement) : Protocol → Protocol
  | .call t bs next => .call t bs fun b => cut dest (next b)
  | .test t next => .test t fun b => cut dest (next b)
  | .enter xs _ =>
    match pin dest xs.values with
    | some bs => .again bs
    | none => .unsupported "incompatible piece layout"
  | .again .. => .unsupported "unexpected backedge before a join"
  | other => other

def ContinuesAt (dest : List Placement) (then_ : Protocol) : Protocol → Prop
  | .call _ _ next | .test _ next => ∀ b, ContinuesAt dest then_ (next b)
  | .enter _ k => k dest = then_
  | _ => True

theorem prepared (part : Protocol) (more : Protocol) :
    ContinuesAt dest (prepare sigs sig dest [] more) (prepare sigs sig ps prev (follow n more part)) := by
  induction part generalizing prev with
  | enter | free | unsupported => trivial
  | returns | again => simp only [follow,prepare]; split <;> first | rfl | trivial
  | call _ _ _ ih | test _ _ ih =>
    simp only [follow,prepare]
    split <;> first | trivial | exact fun b => ih b

theorem final {plan : Protocol} (ok : Allows env point (cut dest plan) trace) : Allows env point plan trace := by
  induction plan generalizing trace with
  | free | unsupported | returns => exact ok
  | again => cases ok
  | enter => simp only [cut] at ok; split at ok <;> cases ok
  | test _ _ ih => cases ok with
    | test value more => exact .test value (ih _ more)
  | call _ _ _ ih => cases ok with
    | request args => exact .request args
    | call hit args more => exact .call hit args (ih _ more)

theorem join {plan : Protocol} (site : ContinuesAt dest then_ plan) (arrival : Arrives env values (cut dest plan) before)
    (ready : Fits env values next) (more : Allows ⟨next,tail⟩ point then_ tail) :
    Allows env point plan (before ++ tail) := by
  induction plan generalizing before with
  | free | returns | unsupported | again => cases arrival
  | enter xs k =>
    simp only [cut] at arrival
    split at arrival <;> try contradiction
    rename_i bs pinned
    cases arrival
    exact .enter ⟨_,pinned,ready⟩ .nil (site.symm ▸ more)
  | test _ _ ih => cases arrival with
    | test value rest => exact .test value (ih _ (site _) rest)
  | call _ _ _ ih => cases arrival with
    | call t inputs rest => exact .call t inputs (ih _ (site _) rest)

end Joins

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
