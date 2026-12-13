-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Region
import ViveProofs.Parser.Declarations.Module

/-! Preparation maps an external declaration to a logical function
    and its native target, or retains a local function's mode and site. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame.Logical (Provider Prepared readPeer readProvider prepareHeader providerHead? progressAt argumentStart)
open Declarations (except_bind_ok)
open Direct (word word_test)

def Introducer (ts : Array Token) (start : Nat) :=
  ∃ h : start < ts.size, (ts[start].text = "fn" ∨ ts[start].text = "proc") ∧
    ∀ j (prev : j < start), (ts[j]'(Nat.lt_trans prev h)).text ∉ ["fn","proc"]

theorem introducer_iff : providerHead? ts = some i ↔ Introducer ts i := by
  simp [Introducer,providerHead?,Array.findIdx?_eq_some_iff_getElem]

def externalTokens (ts : Array Token) (start binding : Nat) :=
  let body := ts.extract start ts.size
  #[ts[0]!.toSite.token body[0]!.text] ++ body.extract 1 binding ++ #[body.back!]

/-- The first callable introducer and outer assignment delimit the
    provider mode, signature and target independently of the name. -/
def Binding (path : String) (ts : Array Token) (out : Array Token × Provider) :=
  let kind := ts[1]!.text
  kind ∈ ["c","region"] ∧ ∃ start, Introducer ts start ∧
    let body := ts.extract start ts.size
    ∃ i, External.Assignment body i ∧ ∃ target end_,
      (if kind = "region" then External.Region else External.Target)
        {path,tokens := body,pos := i+1} target end_ ∧
      (externalTokens ts start i, {contract := (ts.extract 1 start).toList.map (·.text),target}) = out

theorem binding_iff : readProvider path ts = .ok out ↔ Binding path ts out := by
  unfold readProvider Binding
  dsimp only
  simp only [←introducer_iff,←External.assignment_iff]
  by_cases native_ : ts[1]!.text ∈ ["c","region"]
  · cases head : providerHead? ts with
    | none => simp [native_,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
    | some start =>
      cases mark : Vive.Surface.Frame.Logical.assignment? (ts.extract start ts.size) with
      | none => simp [native_,mark,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
      | some i =>
        by_cases region : ts[1]!.text = "region" <;>
          simp [native_,mark,region,except_bind_ok,Prod.exists,finish_iff,External.region_iff,External.target_iff,
            externalTokens,pure,Except.pure,and_assoc]
  · simp [native_,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]

def exported (ts : Array Token) := ts[0]?.any (·.text == "pub")
def spelling (ts : Array Token) := if exported ts then ts.extract 1 ts.size else ts

def Preparation (path : String) (ts : Array Token) (out : Prepared) :=
  let raw := spelling ts
  if word raw 0 = some "extern" then
    ∃ tokens provider, Binding path raw (tokens,provider) ∧
      {tokens,provider := some provider} = out
  else
    ∃ input peer tokens mode column, readPeer path raw (exported ts) = .ok (input,peer) ∧
      Direct.Arithmetic input (tokens,mode,column) ∧
      {tokens,mode,column,peer? := peer,progress := progressAt input (argumentStart input)} = out

theorem prepare_iff : prepareHeader path ts = .ok out ↔ Preparation path ts out := by
  unfold prepareHeader Preparation spelling exported
  dsimp only
  simp only [word_test]
  generalize (if word ts 0 = some "pub" then ts.extract 1 ts.size else ts) = raw
  by_cases ext : word raw 0 = some "extern" <;>
    simp [ext,except_bind_ok,Prod.exists,binding_iff,Direct.arithmetic_iff,pure,Except.pure]

theorem Preparation.provider (h : Preparation path ts out) (ext : out.provider = some p) :
    word (spelling ts) 0 = some "extern" ∧ Binding path (spelling ts) (out.tokens,p) :=
  by
    unfold Preparation at h
    dsimp only at h
    split at h
    · obtain ⟨_,_,read,rfl⟩ := h
      cases ext
      exact ⟨by assumption,read⟩
    · obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
      cases ext

end ViveProofs.Parser.Headers
