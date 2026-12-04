-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Windows
import ViveProofs.Effects.Link.Headings

/-! The source forwarding syntax has no authored grant. Both the
    ordinary and mixed readers produce that form from the actual
    declaration; the selected callee supplies its callable grant. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface
open ViveProofs.Parser.Declarations
open ViveProofs.Parser.Modules (readModuleParts_iff Context)

private theorem listed (xs : Items completeBodies path role s ds t) (mem : d ∈ ds) :
    ∃ u v, Item completeBodies path role u d v := by
  induction xs with
  | stop _ => cases mem
  | next _ it _ ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ⟨_,_,it⟩
    · exact ih rest

private theorem parsed (read : parseModule path text role = .ok u) (mem : d ∈ u.declarations) :
    ∃ s t, Item completeBodies path role s d t := by
  obtain ⟨_,_,_,_,_,_,_,items,_⟩ := parseModule_document_iff.mp read
  exact listed items (Array.mem_toList.mpr mem)

theorem item (read : Manifest.Read body file path text u) (mem : d ∈ u.declarations) :
    ∃ role s t, Item completeBodies file role s d t := by
  cases body
  · exact ⟨_,parsed read mem⟩
  rcases read with ordinary|⟨_,mixed⟩
  · exact ⟨_,parsed ordinary mem⟩
  have step {parts} (read : readModuleParts file text (some path) .implementation = .ok parts)
      (at_ : d ∈ parts.values.declarations) : ∃ s t, Item completeBodies file .implementation s d t := by
    cases readModuleParts_iff.mp read with
    | explicit_ => simp [ViveProofs.Parser.Modules.interfaceOf] at at_
    | paired _ scan form =>
      obtain ⟨_,_,_,itm,_⟩ := form.member (Context.ofMixed scan) at_
      exact ⟨_,_,itm⟩
  exact ⟨_,step mixed mem⟩

def Bare (f : FunctionDecl) := ∀ n bs, f.body = .forwarding n bs → f.effects = none

private theorem unmarked (read : Call completeBodies pub idx role s f t) : Bare f := by
  cases read with
  | redirect _ tail =>
    cases tail with
    | operation _ _ _ _ decl => rw [decl.2]; simp [Bare]
    | forwarding => simp [Bare]
  | lexical _ _ _ tail =>
    cases tail with
    | body _ _ _ _ decl => rw [decl.2]; simp [Bare]
  | value body =>
    obtain ⟨_,_,_,sig,ending⟩ := body
    cases ending with
    | statements => simp [Bare]
    | terminator _ => cases sig; simp [Bare]
    | provider => simp [Bare]

private def Decoded : DeclValue → Prop
  | .function f => Bare f ∧ Mask (mask f.effects)
  | _ => True

private theorem unmarked_body (body : Body completeBodies path role pub idx s v t) : Decoded v.2.1 := by
  cases body with
  | nominal _ _ decl => cases decl <;> rename_i form <;> cases form <;> simp [Decoded]
  | implementation _ decl => cases decl; simp [Decoded]
  | projection _ decl => cases decl; simp [Decoded]
  | frame _ decl => cases decl; simp [Decoded,ViveProofs.Parser.Frames.project,Bare,Mask,mask]
  | callable _ _ read => exact ⟨unmarked read,Effects.Link.call_mask read⟩

theorem parsed_form (read : Manifest.Read body file path text u) (mem : d ∈ u.declarations) (decl : d.value = .function f) :
    Bare f ∧ Mask (mask f.effects) := by
  have clean : Decoded d.value := by
    obtain ⟨_,_,_,_,it⟩ := item read mem
    exact unmarked_body it
  rw [decl] at clean
  exact clean

theorem unannotated (read : Manifest.Read body file path text u) (mem : d ∈ u.declarations) (decl : d.value = .function f) :
    Bare f := (parsed_form read mem decl).1

end ViveProofs.Effects.Package.Grants
