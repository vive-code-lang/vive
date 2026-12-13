-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Blocks
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Build

/-! The closing marker replaces an offset declaration by its
    payload and companion. Their headers retain the same visibility
    and source metadata. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Source (Declaration Line)
open Vive.Core (WordWidth)
open Header (Name)

def visible (hidden : Bool) := if hidden then ["private"] else []

def start (hidden : Bool) (n : String) (w : WordWidth) := visible hidden ++ ["table",n,spelling w]
def clause (idx : String) (w : WordWidth) := ["offsets",idx,spelling w]

def Has (d : Declaration) (n : String) (w : WordWidth) (idx : String) (iw : WordWidth) :=
  d.header.words = start d.isPrivate n w ++ clause idx iw ∧ Name n ∧ Name idx

def title (d : Declaration) (n : String) (w : WordWidth) : Line :=
  {d.header with content := .text (start d.isPrivate n w)}

def primary (d : Declaration) (n : String) (w : WordWidth) (idx : String) (iw : WordWidth) :=
  {d with header := title d n w, tableType? := some (.rows idx (spelling iw))}

def index (d : Declaration) (n : String) (w : WordWidth) (xs : List (List UInt64)) : Declaration :=
  {header := title d n w, body := (rows d xs).toArray}

theorem Has.arguments (h : Has d name wd idx iw) :
    Vive.Source.TableOffsets.arguments d = ["table",name,spelling wd,"offsets",idx,spelling iw] := by
  unfold Vive.Source.TableOffsets.arguments
  rw [h.1]
  cases d.isPrivate <;> rfl

def install (m : Vive.Source.Module) (a b : Declaration) := {m with declarations := (m.declarations.push a).push b}

theorem finished (h : Has d name wd idx iw) (items : Decoding wd d.body.toList xs) :
    Vive.Source.Blocks.finishBlock m d = .ok (install m (primary d name wd idx iw) (index d idx iw xs)) := by
  simp [Vive.Source.Blocks.finishBlock,h.arguments,built items,bind,Except.bind,pure,Except.pure,
    install,primary,index,title,start,visible]

theorem qualifier (h : d.header.words = "policy"::ws) :
    Vive.Source.Blocks.finishBlock m d = .ok {m with declarations := m.declarations.push d} := by
  simp [Vive.Source.Blocks.finishBlock,Vive.Source.TableOffsets.arguments,h,pure,Except.pure]

theorem policy (h : d.header.words = "policy"::"table"::ws) :
    (Vive.Frontend.Inputs.classify path d).isOk = false := by
  have source : (Vive.Frontend.locatedLine path d.header).words = "policy"::"table"::ws := h
  simp [Vive.Frontend.Inputs.classify,Vive.Frontend.Inputs.worker,Vive.Frontend.Inputs.nominalHead,
    source,Declaration.words,h,bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool]

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
