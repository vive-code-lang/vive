-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.State

/-! Lexical marks compose in statement order. An
    already-transferring block admits an empty tail. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

theorem list (forms : ∀ a ∈ xs, Good plan env a) (ctx : Conversions.Scripts.Entry plan q) (e : q.env = env)
    (ok : Parser.Reads (Blocks.scan xs lead stop) q y z) : Journey plan q z (cmds xs) := by
  induction xs generalizing q lead stop with
  | nil =>
    have same : q = z := (EStateM.Result.ok.inj ok).2
    subst z
    exact ⟨⟨[],Conversions.erased (Change.quiet ctx.context.ready rfl rfl rfl).block⟩,fun σ _ => ⟨skip,.nil,.refl q σ⟩⟩
  | cons a xs ih =>
    cases stop with
    | true =>
      obtain ⟨_,bad⟩ := Blocks.unreachable_ (s := a) (lead := lead) xs q
      cases ok.symm.trans bad
    | false =>
      rw [Blocks.continue_] at ok
      obtain ⟨_,_,one,rest⟩ := (reads_bind ..).mp ok
      have p := (forms a (.head _)).journey ctx e one
      have k := ih (fun _ m => forms _ (.tail _ m)) (p.after ctx) (p.env.trans e) rest
      exact p.join k (fun a b => .cons a b)

theorem block {xs : Array Stmt} (each : ∀ s ∈ xs, Good plan env s) : Block plan env xs := by
  intro q top x z ctx eq ok
  rw [Blocks.body] at ok
  exact list (fun _ k => each _ (Array.mem_toList.mp k)) ctx eq ok

end ViveProofs.Inference.Bodies.Occurrences.Statements
