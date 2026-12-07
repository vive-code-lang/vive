-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Provider.Callback

/-! A physical provider contributes one worker. Its frame is
    resolved under the module imports and lexical type vocabulary. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (Proc)
open Vive.Core.Syntax (RawProc)
open Vive.Source (Declaration ForeignBinding)
open Vive.Frontend (Inputs Vocabulary procedure locatedLine decorate rawSignature)
open Vive.Frontend.Inputs (classify worker)
open Header (bind_iff)

def Head (ws : List String) := ∃ args, ws = "foreign" :: args ∨ ws = "private" :: "foreign" :: args

def pending (path : String) (d : Declaration) (b : ForeignBinding) : RawProc :=
  {header := locatedLine path d.header,name := b.procedure.name,sig := [],frame := some b.procedure.frame,
   isPrivate := d.isPrivate,nativeLeaf := some b.target,foreignMode := b.mode,callback := b.callback,
   effect := b.effect,abi := b.abi}

theorem classify_iff (h : Head d.header.words) : classify path d = .ok item ↔
    ∃ b, d.foreignBinding = .ok b ∧ item = .proc (pending path d b) := by
  have same : (locatedLine path d.header).words = d.header.words := rfl
  obtain ⟨args,h|h⟩ := h
  all_goals
    cases run : d.foreignBinding <;> simp [classify,worker,Declaration.words,same,h,run,
      Vive.Frontend.Inputs.nominalHead,bind,Except.bind,pure,Except.pure,eq_comm,pending]

def finish (v : Vocabulary) (b : ForeignBinding) (p : Proc) (cb : Option (String × List Vive.Core.Ty))
    (effect : Option Vive.Core.Effects.Provider) (abi : Option Vive.Core.Foreign.CCall) :=
  let firstOwnerEdit? := Vive.Core.Foreign.firstOwnerEdit? v.records b.target p.args
  let callbackPrefix := (b.callback.map (·.2.length)).getD 0
  {p with nativeLeaf := some b.target,firstOwnerEdit?,foreignMode := b.mode,callback := cb,callbackPrefix,providerEffect := effect,cCall? := abi}

/-- The typed frontend interprets the ABI after the physical reader
    has identified its source word. -/
def DirectABI (spec : String) (out : Vive.Core.Foreign.CCall) := Vive.Frontend.Provider.cCall spec = .ok out

private theorem abi_option (spec : Option String) :
    (spec.mapM fun w => Vive.Core.problemAt loc (Vive.Frontend.Provider.cCall w)) = .ok out ↔
      Option.Rel DirectABI spec out :=
  Types.option_iff _ _ (fun _ _ => Linked.problem_iff)

def Typed (v : Vocabulary) (f : Inputs) (d : Declaration) (b : ForeignBinding) (p : Proc) :=
  ∃ n base, Resolved.Contract v.types.resolve f.imports (locatedLine f.path d.header).location f.path
    b.procedure.name d.isPrivate (Vive.Frontend.providerFrame v.types.resolve (some b.target) b.procedure.frame) n base ∧
    let h := decorate (pending f.path d b) base
    ∃ callback effect abi, Option.Rel (Callback v.types h) b.callback callback ∧
      Option.Rel (Annotation h) b.effect effect ∧ Option.Rel DirectABI b.abi abi ∧ p = finish v b h callback effect abi

theorem typed_iff (v : Vocabulary) : Linked.read v f (pending f.path d b) = .ok p ↔ Typed v f d b p := by
  simp only [Linked.read,Vocabulary.scoped,procedure,pending,rawSignature,Bool.false_eq_true,if_false,pure_bind]
  simp only [bind_iff,Linked.problem_iff,Resolved.read_iff,callback_option,effect_option,abi_option]
  simp only [pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,rfl,base,⟨n,head⟩,cb,c,eff,e,abi,a,rfl⟩
    exact ⟨n,base,head,cb,eff,abi,c,e,a,rfl⟩
  · rintro ⟨n,base,head,cb,eff,abi,c,e,a,rfl⟩
    exact ⟨_,rfl,base,⟨n,head⟩,cb,c,eff,e,abi,a,rfl⟩

end ViveProofs.CoreSyntax.Physical.Provider
