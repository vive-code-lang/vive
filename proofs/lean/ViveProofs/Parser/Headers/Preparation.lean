-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Binding
import ViveProofs.Parser.Headers.Trust
import ViveProofs.Parser.Declarations.Module

/-! Preparation maps an external declaration to a logical function
    and its native target, or retains a local function's mode and site. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame.Logical (Provider Prepared readPeer adapterName readRegion readProvider explicitHeader prepareHeader providerMode progressAt argumentStart)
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
  · cases found : Vive.Surface.Frame.Logical.assignment? ts with
    | none => simp [c,found,bind,Except.bind,Vive.Surface.failAt,pure,Except.pure]
    | some i =>
      simp only [c,found,↓reduceIte,except_bind_ok,Prod.exists,finish_iff,External.target_iff,externalTokens]
      simp [pure,Except.pure,and_assoc]
  · simp [c,bind,Except.bind,Vive.Surface.failAt]

def DirectName (n : String) :=
  Grammar.Lexical.Name n false ∨
    ∃ (kind : Vive.Core.Foreign.HeaderRead) (label : String),
      Grammar.Lexical.Name label false ∧ kind.mark ++ label = n

def ValidTarget (target : List String) : Prop :=
  (∃ n tail, target = "c" :: n :: tail ∧ DirectName n) ∨
  (∃ a b, target = ["region",a,b] ∧ Grammar.Lexical.Name a false ∧
     (Grammar.Lexical.Name b false ∨ b = Vive.Surface.Frame.Logical.singleExtent a)) ∨
  (∃ mode worker, mode ∈ ["edit","initialize"] ∧ target = ["region",adapterName mode,"-","via",worker])

theorem Foreign.valid (h : Foreign path ts export_ (raw,p)) :
    ValidTarget p.target ∧ "nounwind" ∈ p.contract ∧ p.exported = export_ := by
  obtain ⟨_,_,_,_,_,target,_,trust,eq⟩ := h
  obtain ⟨n,_,source,_,_,_,_,_,_,_,_,rfl⟩ := target
  cases eq
  refine ⟨.inl ⟨n,_,rfl,?_⟩,trust.nounwind,rfl⟩
  split at source
  · exact .inl (source.2.1 ▸ source.1)
  · exact .inr ⟨_,_,source.2.1,source.2.2.1⟩

def RegionExtent (ts : Array Token) (i : Nat) (a b : String) : Prop :=
  (i+3 = ts.size ∧ b = Vive.Surface.Frame.Logical.singleExtent a) ∨
  (i+4 = ts.size ∧ ∃ extent, ts[i+2]? = some extent ∧ Grammar.Lexical.Name extent.text false ∧ b = extent.text)

def Region (path : String) (ts : Array Token) (exported : Bool) (out : Array Token × Provider) :=
  ∃ i address, External.Binding ts i address ∧
    if address.text ∈ ["edit","initialize"] ∧ i+4 < ts.size then
      ∃ n t, External.Callback {path,tokens := ts,pos := i+2} ["via",n] t ∧
        (externalTokens ts 2 i, {exported, contract := ["nounwind","noescape"], target := ["region",adapterName address.text,"-","via",n]}) = out
    else ∃ b, RegionExtent ts i address.text b ∧
      (externalTokens ts 2 i, {exported, contract := ["nounwind","noescape"], target := ["region",address.text,b]}) = out

theorem region_iff : readRegion path ts export_ = .ok out ↔ Region path ts export_ out := by
  unfold readRegion Region RegionExtent
  simp only [←External.binding_iff,←Grammar.Lexical.name_iff]
  cases found : Vive.Surface.Frame.Logical.cBinding? ts with
  | none => simp [found,Vive.Surface.failAt]
  | some pair =>
    obtain ⟨i,name⟩ := pair
    simp only [found,Option.some.injEq,Prod.mk.injEq,and_assoc,exists_and_left,exists_eq_left',Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    by_cases special : name.text ∈ ["edit","initialize"] ∧ i+4 < ts.size
    · simp only [if_pos special,except_bind_ok,Prod.exists,finish_iff,External.callback_iff]
      constructor
      · rintro ⟨route,t,read,ok⟩
        split at ok <;> try contradiction
        exact ⟨_,t,read,Except.ok.inj ok⟩
      · rintro ⟨n,t,read,eq⟩
        exact ⟨["via",n],t,read,congrArg Except.ok eq⟩
    simp only [if_neg special]
    by_cases single : i+3 = ts.size
    · have no : i+4 ≠ ts.size := by omega
      simp [found,single,no,externalTokens,and_assoc,pure,Except.pure,bind,Except.bind,Functor.map,Except.map]
    · cases extent : ts[i+2]? <;> simp [found,single,extent,externalTokens,Vive.Surface.failAt,and_assoc,Functor.map,Except.map]
      split <;> simp_all [pure,Except.pure,bind,Except.bind,Functor.map,Except.map,and_assoc] <;> grind

def Binding (path : String) (ts : Array Token) (exported : Bool) (out : Array Token × Provider) :=
  if word ts 1 = some "region" then Region path ts exported out else Foreign path ts exported out

theorem Binding.valid (h : Binding path ts export_ (raw,p)) :
    ValidTarget p.target ∧ "nounwind" ∈ p.contract ∧ p.exported = export_ := by
  unfold Binding at h
  split at h
  · obtain ⟨_,_,address,route⟩ := h
    split at route
    · rename_i special
      obtain ⟨n,_,_,eq⟩ := route
      cases eq
      exact ⟨.inr (.inr ⟨_,n,special.1,rfl⟩),List.mem_cons_self ..,rfl⟩
    obtain ⟨_,extent,eq⟩ := route
    cases eq
    refine ⟨.inr (.inl ⟨_,_,rfl,address.2.2,?_⟩),List.mem_cons_self ..,rfl⟩
    rcases extent with ⟨_,single⟩ | ⟨_,_,_,name,rfl⟩
    · exact .inr single
    · exact .inl name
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
