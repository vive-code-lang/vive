-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Provider.Effects

/-! Name roles in a physical provider distinguish the declaration,
    its native target and an optional callback application. -/
namespace ViveProofs.CoreSyntax.Ebnf.Provider
open Vive.Source (ForeignBinding)
open Vive.Core (NativeLeaf nameArg declaredProc typeApplication)
open Vive.Core.Foreign (isCSymbol)
open Grammar.Rule (ref)

def Target : NativeLeaf → Prop
  | .external s => isCSymbol s
  | .indirect member => Header.Name member
  | .region a b => Header.Name a ∧ Header.Name b
  | _ => False

def Applies (s : String) := ∃ n args, Types.NameArgs s n args

def ValidCallback (cb : Option String) := ∀ s, cb = some s → Applies s

/-- ABI arguments name C types. An identifier such as `array` has no
    storage-type arity inside a C pointer annotation. -/
def ValidABI (spec : Option String) := ∀ s, spec = some s → ∃ n args, Types.Application s n args

structure Lexical (b : ForeignBinding) : Prop where
  declaration : ∃ n, Types.Declaration b.procedure.name n
  target : Target b.target
  callback : ValidCallback b.callback
  effect : ValidEffect b.effect
  abi : ValidABI b.abi

def targetValid : NativeLeaf → Bool
  | .external s => isCSymbol s
  | .indirect member => Vive.Identifier.valid member true
  | .region a b => Vive.Identifier.valid a true && Vive.Identifier.valid b true
  | _ => false

theorem targetValid_iff : targetValid leaf ↔ Target leaf := by
  cases leaf <;> simp [targetValid,Target,Grammar.Lexical.name_iff]

def valid (b : ForeignBinding) :=
  (declaredProc b.procedure.name).isOk && targetValid b.target && b.callback.all (nameArg · |>.isOk) &&
    b.effect.all (Physical.Provider.spelling ·.2) && b.abi.all (typeApplication · |>.isOk)

private theorem applies (w : String) : (nameArg w).isOk ↔ Applies w := by
  simp only [isOk_iff,Prod.exists,Types.nameArgs_iff,Applies]

private theorem application (w : String) : (typeApplication w).isOk ↔ ∃ n args, Types.Application w n args := by
  simp only [isOk_iff,Prod.exists,Types.typeApplication_iff]

theorem valid_iff (b : ForeignBinding) : valid b ↔ Lexical b := by
  have cb (c : Option String) : c.all (nameArg · |>.isOk) ↔ ValidCallback c := by
    cases c <;> simp [ValidCallback,applies]
  have ef (e : Option (Bool × String)) : e.all (Physical.Provider.spelling ·.2) ↔ ValidEffect e := by
    cases e <;> simp [ValidEffect,Physical.Provider.spelling_iff]
  have schema (s : Option String) : s.all (typeApplication · |>.isOk) ↔ ValidABI s := by
    cases s <;> simp [ValidABI,application]
  simp only [valid,Bool.and_eq_true,targetValid_iff,cb,ef,schema,isOk_iff,Types.declaredProc_iff,and_assoc]
  exact ⟨fun ⟨d,t,c,e,a⟩ => ⟨d,t,c,e,a⟩,fun l => ⟨l.declaration,l.target,l.callback,l.effect,l.abi⟩⟩

def targetWords : NativeLeaf → List String
  | .external s => ["c",s]
  | .indirect member => ["vtable",member]
  | .region a b => ["region",a,b]
  | _ => []

theorem Rules.target (r : Rules g) (symbol : Header.ForeignHead mode proc tail ws leaf) (h : Target leaf) :
    Written g (ref "foreign-target") (targetWords leaf) := by
  cases symbol with
  | external => exact ((Written.lit "c").seq (Written.symbol h)).grant (r.forms _ direct (by simp [shapes]))
  | indirect => exact ((Written.lit "vtable").seq (Written.name h)).grant (r.forms _ indirect (by simp [shapes]))

theorem via (h : ValidCallback cb) : Written g callback (Header.callbackWords cb) := by
  cases cb with
  | none => exact Written.absent
  | some s => exact ((Written.lit "via").seq (Written.generic (.inl (h _ rfl)))).present

theorem schema (h : ValidABI spec) : Written g abi (Header.abiWords spec) := by
  cases spec with
  | none => exact Written.absent
  | some s =>
    have word : vocabulary.token "ABI-SCHEMA" s := by
      simp only [vocabulary,application]
      exact h s rfl
    exact ((Written.lit "abi").seq (Written.one (.token word))).present

end ViveProofs.CoreSyntax.Ebnf.Provider
