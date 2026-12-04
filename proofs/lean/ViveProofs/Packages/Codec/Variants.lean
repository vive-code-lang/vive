-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Fields

namespace ViveProofs.Packages.Codec
open Lean (FromJson ToJson fromJson? toJson)
variable {α β : Type}

def choice (read : Except String α) := read.orElseLazy (fun _ => .error "no inductive constructor matched")

def result (x : α) : Except String α := .ok x

def receive [FromJson α] [ToJson α] (x : α) (k : α → Except String β) := fromJson? (toJson x) >>= k

theorem receive_eq [FromJson α] [ToJson α] [Roundtrip α] (x : α) (k : α → Except String β) :
    receive x k = k x := by rw [receive,Roundtrip.restored]; rfl

open Lean Meta Elab Tactic Conv

def arguments (done : Name) (receive : Expr → Expr → MetaM Expr) (ctor : Expr) : List Expr → MetaM Expr
  | [] => mkAppM done #[ctor]
  | arg :: args => do
    withLocalDeclD `x (← inferType arg) fun x => do
      let rest ← arguments done receive (mkApp ctor x) args
      receive arg (← mkLambdaFVars #[x] rest)

/-- Expose the payload decoders of the selected variant. Changing
    the left side checks that the actual derived tag reader reduces
    to these decoders, in the same order and with the same fallback. -/
elab "unpack_variant" : conv => withMainContext do
  let .app _ (.app _ value) ← getLhs | throwError "expected reading a serialized value"
  let args := value.getAppArgs
  let f := value.getAppFn
  let ctor ← getConstInfoCtor f.constName!
  let read ← arguments ``result (fun x k => mkAppM ``receive #[x,k]) (mkAppN f (args.extract 0 ctor.numParams)) (args.toList.drop ctor.numParams)
  changeLhs (← mkAppM ``choice #[read])

macro "restore_variant " x:ident : tactic =>
  `(tactic| cases $x:ident <;> (conv => lhs; unpack_variant) <;> simp only [receive_eq,result,choice,Except.orElseLazy])

macro "record_codec " ty:term : command =>
  `(instance : Roundtrip $ty := ⟨fun x => by restore_fields⟩)

macro "variant_codec " ty:term : command =>
  `(instance : Roundtrip $ty := ⟨fun x => by restore_variant x⟩)

macro "payload_codec " ty:term : command =>
  `(instance : Payload $ty := ⟨fun x h => by cases x <;> cases h⟩)

end ViveProofs.Packages.Codec
