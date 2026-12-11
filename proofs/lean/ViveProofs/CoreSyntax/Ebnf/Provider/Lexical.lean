-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Provider.Effects
import ViveProofs.Text.Prefix

/-! Name roles in a physical provider distinguish the declaration,
    its native target and an optional callback application. -/
namespace ViveProofs.CoreSyntax.Ebnf.Provider
open Vive.Source (ForeignBinding)
open Vive.Core (NativeLeaf nameArg declaredProc typeApplication)
open Vive.Core.Foreign (isCSymbol HeaderRead)
open Grammar.Rule (ref)

def Target : NativeLeaf → Prop
  | .external s => isCSymbol s ∨ ∃ op name, HeaderRead.parse? s = some (op,name) ∧ isCSymbol name
  | .indirect member => Header.Name member
  | .region op =>
    let (a,b) := op.fields
    Header.Name a ∧ (Header.Name b ∨ b = "1" ∨ b = "-")
  | _ => False

def Applies (s : String) := ∃ n args, Types.NameArgs s n args

def ValidCallback (cb : Option (String × List String)) :=
  ∀ c, cb = some c → Applies c.1 ∧ ∀ n ∈ c.2, Header.Name n

def validCallback (c : String × List String) :=
  (nameArg c.1).isOk && c.2.all (Vive.Identifier.valid · true)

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
  | .external s => isCSymbol s || (HeaderRead.parse? s).any (fun pair => isCSymbol pair.2)
  | .indirect member => Vive.Identifier.valid member true
  | .region op =>
    let (a,b) := op.fields
    Vive.Identifier.valid a true && (Vive.Identifier.valid b true || b == "1" || b == "-")
  | _ => false

theorem targetValid_iff : targetValid leaf ↔ Target leaf := by
  cases leaf <;> simp [targetValid,Target,Grammar.Lexical.name_iff,or_assoc]
  case external s => cases HeaderRead.parse? s <;> simp [Option.any,Prod.ext_iff,and_assoc]

def valid (b : ForeignBinding) :=
  (declaredProc b.procedure.name).isOk && targetValid b.target && b.callback.all validCallback &&
    b.effect.all (Physical.Provider.spelling ·.2) && b.abi.all (typeApplication · |>.isOk)

private theorem applies (w : String) : (nameArg w).isOk ↔ Applies w := by
  simp only [isOk_iff,Prod.exists,Types.nameArgs_iff,Applies]

private theorem application (w : String) : (typeApplication w).isOk ↔ ∃ n args, Types.Application w n args := by
  simp only [isOk_iff,Prod.exists,Types.typeApplication_iff]

theorem valid_iff (b : ForeignBinding) : valid b ↔ Lexical b := by
  have cb (c : Option (String × List String)) : c.all validCallback ↔ ValidCallback c := by
    cases c <;> simp [ValidCallback,validCallback,applies,Grammar.Lexical.name_iff]
  have ef (e : Option (Bool × String)) : e.all (Physical.Provider.spelling ·.2) ↔ ValidEffect e := by
    cases e <;> simp [ValidEffect,Physical.Provider.spelling_iff]
  have schema (s : Option String) : s.all (typeApplication · |>.isOk) ↔ ValidABI s := by
    cases s <;> simp [ValidABI,application]
  simp only [valid,Bool.and_eq_true,targetValid_iff,cb,ef,schema,isOk_iff,Types.declaredProc_iff,and_assoc]
  exact ⟨fun ⟨d,t,c,e,a⟩ => ⟨d,t,c,e,a⟩,fun l => ⟨l.declaration,l.target,l.callback,l.effect,l.abi⟩⟩

def targetWords : NativeLeaf → List String
  | .external s => ["c",s]
  | .indirect member => ["vtable",member]
  | .region op =>
    let (a,b) := op.fields
    ["region",a,b]
  | _ => []

private theorem read_spelling {op : HeaderRead} {text name : String} (parsed : HeaderRead.parse? text = some (op,name)) :
    text = op.mark ++ name := by
  obtain ⟨k,found,pair⟩ := Option.bind_eq_some.mp parsed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pair)
  have pre := List.find?_some found
  obtain ⟨rest,eq⟩ := (Text.startsWith_iff ..).mp pre
  apply String.ext
  rw [String.data_append, Text.drop_eq]
  change text.data = k.mark.data ++ rest at eq
  change text.data = k.mark.data ++ text.data.drop k.mark.data.length
  rw [eq, List.drop_left]

theorem Rules.target (r : Rules g) (symbol : Header.ForeignHead mode proc tail ws leaf) (h : Target leaf) :
    Written g (ref "foreign-target") (targetWords leaf) := by
  cases symbol with
  | external =>
    rcases h with h | ⟨op,n,parsed,valid⟩
    · exact ((Written.lit "c").seq (Written.symbol h)).grant (r.forms _ direct (by simp [shapes]))
    · rw [read_spelling parsed]
      have member : Packed g (.token "C-SYMBOL") n := ⟨[n],.token valid,(pack_one _).symm⟩
      exact ((Written.lit "c").seq (Written.whole ((Packed.lit op.mark).seq member))).grant
        (r.forms _ (read op) (by cases op <;> simp [shapes]))
  | indirect => exact ((Written.lit "vtable").seq (Written.name h)).grant (r.forms _ indirect (by simp [shapes]))

theorem via (h : ValidCallback cb) : Written g callback (Header.callbackWords cb) := by
  cases cb with
  | none => exact Written.absent
  | some c =>
    obtain ⟨target,names⟩ := c
    obtain ⟨app,known⟩ := h _ rfl
    have slots : Written g captures (if names = [] then [] else ["bind",String.intercalate "," names]) := by
      split
      · exact Written.absent
      · rename_i some_
        exact ((Written.lit "bind").seq (Written.whole (Packed.list "," some_ (fun _ m => Packed.name (known _ m))))).present
    exact ((Written.lit "via").seq ((Written.generic (.inl app)).seq slots)).present

theorem schema (h : ValidABI spec) : Written g abi (Header.abiWords spec) := by
  cases spec with
  | none => exact Written.absent
  | some s =>
    have word : vocabulary.token "ABI-SCHEMA" s := by
      simp only [vocabulary,application]
      exact h s rfl
    exact ((Written.lit "abi").seq (Written.one (.token word))).present

end ViveProofs.CoreSyntax.Ebnf.Provider
