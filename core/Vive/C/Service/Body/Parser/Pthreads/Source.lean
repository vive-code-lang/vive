-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Pthreads.Syntax
import Vive.C.Service.Body.Parser

/-!
# Reading a trampoline and parent label from the same emitted unit

Locate the function body by its C declaration name, which may
have a private-row forwarding adapter. The preceding declarations
supply its possible trampolines. Read the exact site in the
preprocessor-selected tokens at the worker’s current label.
-/
namespace Vive.C.Service.Body.Parser.Pthreads

open Scalar (Tokens)

structure Group where
  raw : Tokens
  helpers : List Trampoline
  body : Tokens

def group (name : String) : Fuel → Tokens → Option Group
  | .done,_ => none
  | .more next,raw => do
    let (helpers,rest) ← trampolines raw
    let (body,tail) ← firstFunction 0 [] rest
    let (h,_) ← header body
    if h.name == name then return ⟨raw,helpers,body⟩
    group name (next ()) tail

def snippet (src : String) (parent : Function) (label : String) : Option Snippet := do
  let ts ← tokens src
  let part ← group parent.proc.name (.length ts) ts
  let at_ ← afterLabel label part.body
  let (pieces,_) ← forkParts part.helpers parent.proc.vars at_
  let child ← atEntry pieces.trampoline.name part.raw
  return ⟨at_,pieces,child⟩

def located (src : String) (fn : Function) (label : String) (site : Fork) :=
  (snippet src fn label).any fun seen => decide (seen.matches_ site)

def Describes (texts : List String) (fn : Function) (label : String) (site : Fork) :=
  ∃ src ∈ texts, ∃ piece, snippet src fn label = some piece ∧ piece.matches_ site

theorem appears {texts : List String} {label : String} (h : texts.any (fun src => located src fn label site)) : Describes texts fn label site := by
  obtain ⟨raw,mem,hit⟩ := List.any_eq_true.mp h
  unfold located at hit
  cases got : snippet raw fn label
  · simp [got] at hit
  · exact ⟨raw,mem,_,got,by simpa [got] using hit⟩

theorem selected {label : String} (h : Describes (select u profile).definitions fn label site) :
    ∃ text ∈ u.definitions, ∃ preprocessed piece, original profile text = some preprocessed ∧
      snippet preprocessed fn label = some piece ∧ piece.matches_ site := by
  obtain ⟨raw,mem,piece,ok,hit⟩ := h
  obtain ⟨text,mem,src⟩ := List.mem_filterMap.mp mem
  exact ⟨text,mem,raw,piece,src,ok,hit⟩

end Vive.C.Service.Body.Parser.Pthreads
