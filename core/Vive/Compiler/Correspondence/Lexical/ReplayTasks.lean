-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Replay
import Vive.Compiler.Correspondence.Lexical.Joining

/-! Replay a task group through its next admission or worker call.
    When a later worker refuses, an earlier admitted child must
    still run before the group's outcome is available. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Shown

private def combine (back child : Option Terms) :
    Option (Value f (fun v => .done (Task.joined (optional Terms.eval v back) (optional Terms.eval v child))) rs) :=
  match back,child with
  | none,_ => some (.finish none fun _ _ => by simp [optional])
  | some _,none => some (.finish none fun _ _ => by simp [optional])
  | some (.lit flag :: ws),some x =>
    if eq : flag = 0 then some (.finish (some (.lit 0 :: (x ++ ws))) fun _ _ => by
      simp [optional,Terms.eval,Term.eval,eq])
    else some (.finish (some [Term.lit 1,Term.lit 0]) fun _ _ => by
      simp [optional,Terms.eval,Term.eval,Task.joined,eq,Task.denied])
  | _,_ => none

def queue? (g n : String) {back child : Inputs → Task.Work} {f : Facts} (rs : Replies)
    (suffix : ∀ rest, Option (Value f (fun v => back v ()) rest))
    (first : ∀ rest, Option (Value f (fun v => child v ()) rest)) :
    Option (Value f (fun v => Task.queue g n (back v) (child v)) rs) :=
  bind? (k := fun v r => if r.isSome then Task.drain (back v) (child v) else .done (some Task.denied))
    (some (ask (.launch g n) [] rs)) fun permission replies =>
    match permission with
    | none => some (.finish (some [Term.lit 1,Term.lit 0]) fun _ _ => rfl)
    | some _ =>
      bind? (k := fun v later => (child v ()).bind fun x => .done (Task.joined later x)) (suffix replies) fun b remaining =>
        bind? (k := fun v x => .done (Task.joined (optional Terms.eval v b) x)) (first remaining) fun a _ => combine b a

end Shown

end Vive.Compiler.Correspondence.Lexical
