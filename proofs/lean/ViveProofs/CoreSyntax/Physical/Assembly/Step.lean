-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Feature
import ViveProofs.CoreSyntax.Types.Expression

/-! Target rows open a variant. Clobbers and verbatim instructions
    attach to the active variant in their order of appearance. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core (Line)
open Vive.Core.Assembly (Arch Feature InputMode Variant)
open Vive.Core.Syntax.Assembly (architecture target add)
open Grammar.Lexical (Name name_iff)
open Types (Each each_iff)
open Header (bind_iff)

def Target (name : String) (ws : List String) (v : Variant) :=
  ∃ arch features, Architecture name arch ∧ Each (Requirement arch) ws features ∧ v = {arch,features}

private theorem features {ws : List String} (loc : String) :
    (ws.mapM fun token => do
      let some f := Feature.parse arch token | throw s!"{loc}: invalid ISA feature '{token}'"
      return f) = (Except.ok fs : Except String _) ↔ Each (Requirement arch) ws fs := by
  rw [each_iff]
  constructor
  · intro h
    refine h.imp fun w _ _ e => ?_
    cases eq : Feature.parse arch w <;> simp [eq,pure,Except.pure] at e
    cases e; exact requirement eq
  · intro h
    refine h.imp fun _ _ _ e => ?_
    simp [e.read,pure,Except.pure]

theorem target_iff : target loc name ws = .ok v ↔ Target name ws v := by
  unfold target
  constructor
  · intro h
    split at h
    · rename_i arch hit
      obtain ⟨_,read,last⟩ := bind_iff.mp h
      exact ⟨arch,_,architecture_iff.mp hit,(features loc).mp read,(Except.ok.inj last).symm⟩
    · cases h
  · rintro ⟨arch,fs,head,inputs,rfl⟩
    rw [architecture_iff.mpr head]
    exact bind_iff.mpr ⟨_,(features loc).mpr inputs,rfl⟩

def InputNames (xs : List String) := ∀ name ∈ xs, Name name
def Mode (kind : String) : InputMode → Prop
  | .rm => kind = "rm"
  | .scratch => kind = "scratch"

def inputs (v : Variant) (mode : InputMode) (names : List String) : Variant :=
  {v with inputModes := v.inputModes ++ names.map (·,mode)}
def Registers (regs : List String) :=
  ∀ r ∈ regs, Name (Vive.Core.Assembly.registerBase r) ∨ (Vive.Core.Assembly.registerRange? r).isSome
def clobber (v : Variant) (regs : List String) : Variant := {v with clobbers := v.clobbers ++ regs}
def instruction (v : Variant) (text : String) : Variant := {v with instructions := v.instructions.push text}

inductive Step : List String → List Variant → List Variant → Prop
  | target (h : Target n fs v) : Step ("target"::n::fs) vs (v::vs)
  | clobber (h : Registers rs) : Step ("clobber"::rs) (v::vs) (clobber v rs::vs)
  | inputs (role : Mode kind mode) (h : InputNames (n::rs)) :
      Step ("operand"::kind::n::rs) (v::vs) (inputs v mode (n::rs)::vs)
  | instruction : Step ["|",text] (v::vs) (instruction v text::vs)

private theorem registers_iff {rs : List String} :
    (rs.all Vive.Core.Assembly.validClobber) = true ↔ Registers rs := by
  simp [List.all_eq_true,Registers,Vive.Core.Assembly.validClobber,name_iff]

private theorem inputs_iff {names : List String} :
    names.all (Vive.Identifier.valid ·) = true ↔ InputNames names := by
  simp [List.all_eq_true,InputNames,name_iff]

theorem mode_iff : InputMode.parse? kind = some mode ↔ Mode kind mode := by
  unfold InputMode.parse?
  split <;> cases mode <;> simp_all [Mode]

theorem step_iff : add prev ln = .ok vars ↔ Step ln.words prev vars := by
  unfold add
  constructor
  · intro h
    split at h
    · rename_i n fs _ eq
      obtain ⟨v,read,last⟩ := bind_iff.mp h
      cases last
      rw [eq]
      exact .target (target_iff.mp read)
    · rename_i rs v vs eq
      split at h
      · rename_i ok
        cases h
        rw [eq]
        exact .clobber (registers_iff.mp ok)
      · cases h
    · rename_i kind n ns v vs eq
      split at h
      · rename_i mode okMode
        dsimp only at h
        split at h
        · rename_i ok
          cases h
          rw [eq]
          exact .inputs (mode_iff.mp okMode) (inputs_iff.mp ok)
        · cases h
      · cases h
    · rename_i text v vs eq
      cases h
      rw [eq]
      exact .instruction
    · cases h
  · intro h
    generalize eq : ln.words = words at *
    cases h with
    | target start => simp [target_iff.mpr start,bind,Except.bind,pure,Except.pure]
    | clobber regs => simp [registers_iff.mpr regs,clobber,bind,Except.bind,pure,Except.pure]
    | inputs role names =>
      simp [mode_iff.mpr role,inputs_iff.mpr names,inputs,bind,Except.bind,pure,Except.pure]
    | instruction => rfl

end ViveProofs.CoreSyntax.Physical.Assembly
