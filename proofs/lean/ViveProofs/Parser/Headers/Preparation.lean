-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Binding
import ViveProofs.Parser.Headers.Trust
import ViveProofs.Parser.Declarations.Module

/-! Preparation maps an external declaration to a logical function
    and its native target, or retains a local function's mode and site. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame.Logical (Provider Prepared readPeer readRegion readProvider explicitHeader prepareHeader providerMode progressAt argumentStart)
open Declarations (except_bind_ok)
open Direct (word word_test)

def externalTokens (ts : Array Token) (start binding : Nat) :=
  #[ts[0]!.toSite.token "fn"] ++ ts.extract start binding ++ #[ts.back!]

def Foreign (path : String) (ts : Array Token) (exported : Bool) (out : Array Token × Provider) :=
  word ts 1 = some "c" ∧ ∃ i, External.Assignment ts i ∧
    ∃ target t, External.Target {path,tokens := ts,pos := i+1} target t ∧ ∃ cfg, External.Trust ts cfg ∧
      (externalTokens ts cfg.1 i, {exported,contract := cfg.2,target}) = out

theorem foreign_iff : readProvider path ts export_ = .ok out ↔ Foreign path ts export_ out := by
  unfold readProvider Foreign
  simp only [←word_test,←External.assignment_iff,←External.trust_iff,exists_eq_left']
  by_cases c : ts[1]?.any (·.text == "c")
  · cases found : ts.findIdx? (·.text == "=") with
    | none => simp [c,found,bind,Except.bind,Vive.Surface.failAt,pure,Except.pure]
    | some i =>
      simp only [c,found,↓reduceIte,except_bind_ok,Prod.exists,finish_iff,External.target_iff,externalTokens]
      simp [pure,Except.pure,and_assoc]
  · simp [c,bind,Except.bind,Vive.Surface.failAt]

def ValidTarget (target : List String) : Prop :=
  (∃ n tail, target = "c" :: n :: tail ∧ Grammar.Lexical.Name n false) ∨
  (∃ a b, target = ["region",a,b] ∧ Grammar.Lexical.Name a false ∧ Grammar.Lexical.Name b false)

theorem Foreign.valid (h : Foreign path ts export_ (raw,p)) :
    ValidTarget p.target ∧ "nounwind" ∈ p.contract ∧ p.exported = export_ := by
  obtain ⟨_,_,_,_,_,target,_,trust,eq⟩ := h
  obtain ⟨name,_,_,_,_,_,_,_,_,rfl⟩ := target
  cases eq
  exact ⟨.inl ⟨_,_,rfl,name⟩,trust.nounwind,rfl⟩

def Region (ts : Array Token) (exported : Bool) (out : Array Token × Provider) :=
  ∃ i address extent, External.Binding ts i address ∧ ts[i+2]? = some extent ∧
    Grammar.Lexical.Name extent.text false ∧ i+4 = ts.size ∧
    (externalTokens ts 2 i,
      {exported, contract := ["nounwind","noescape"], target := ["region",address.text,extent.text]}) = out

theorem region_iff : readRegion path ts export_ = .ok out ↔ Region ts export_ out := by
  unfold readRegion Region
  simp only [←External.binding_iff,←Grammar.Lexical.name_iff]
  cases found : Vive.Surface.Frame.Logical.cBinding? ts with
  | none => simp [found,Vive.Surface.failAt]
  | some pair =>
    obtain ⟨i,name⟩ := pair
    cases extent : ts[i+2]? <;> simp [found,extent,externalTokens,Vive.Surface.failAt,and_assoc]
    split <;> simp_all [pure,Except.pure,Functor.map,Except.map] <;> grind

def Binding (path : String) (ts : Array Token) (exported : Bool) (out : Array Token × Provider) :=
  if word ts 1 = some "region" then Region ts exported out else Foreign path ts exported out

theorem Binding.valid (h : Binding path ts export_ (raw,p)) :
    ValidTarget p.target ∧ "nounwind" ∈ p.contract ∧ p.exported = export_ := by
  unfold Binding at h
  split at h
  · obtain ⟨_,_,_,address,_,extent,_,eq⟩ := h
    cases eq
    exact ⟨.inr ⟨_,_,rfl,address.2.2,extent⟩,List.mem_cons_self ..,rfl⟩
  · exact h.valid

def exported (ts : Array Token) := ts[0]?.any (·.text == "pub")
def spelling (ts : Array Token) := if exported ts then ts.extract 1 ts.size else explicitHeader ts

def Preparation (path : String) (ts : Array Token) (out : Prepared) :=
  let raw := spelling ts
  if word raw 0 = some "extern" then
    ∃ tokens provider, Binding path raw (exported ts) (tokens,provider) ∧
      {tokens,provider := some provider} = out
  else
    ∃ input peer tokens mode column, readPeer path raw = .ok (input,peer) ∧
      Direct.Arithmetic input (tokens,mode,column) ∧
      {tokens,mode,column,peer? := peer,progress := progressAt input (argumentStart input)} = out

theorem prepare_iff : prepareHeader path ts = .ok out ↔ Preparation path ts out := by
  unfold prepareHeader Preparation spelling exported
  dsimp only
  simp only [word_test]
  generalize (if word ts 0 = some "pub" then ts.extract 1 ts.size else explicitHeader ts) = raw
  by_cases ext : word raw 0 = some "extern" <;> by_cases area : word raw 1 = some "region" <;>
    simp [Binding,ext,area,except_bind_ok,Prod.exists,foreign_iff,region_iff,Direct.arithmetic_iff,pure,Except.pure]

theorem Preparation.provider (h : Preparation path ts out) (ext : out.provider = some p) :
    word (spelling ts) 0 = some "extern" ∧ ValidTarget p.target ∧
      "nounwind" ∈ p.contract ∧ p.exported = exported ts := by
  unfold Preparation at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,read,rfl⟩ := h
    cases ext
    exact ⟨by assumption,read.valid⟩
  · obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
    cases ext

end ViveProofs.Parser.Headers
