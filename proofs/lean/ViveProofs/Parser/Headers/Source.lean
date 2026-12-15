-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Parser.Headers.Preparation
import ViveProofs.Parser.Headers.Finished
import ViveProofs.Parser.Headers.Substitution
import ViveProofs.Parser.Headers.Defaults

/-! Complete source relation for a logical procedure. Preparation
    identifies the provider, progress and arithmetic annotations;
    substitution resolves the declared signature and its qualifier;
    the normalized token sequence supplies the checked procedure. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor lex)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Header Signatures SignatureTemplate parseTokens header)

def readerStart (path : String) (input : Array Token) (shared : Nat)
    (selected : Option (SignatureTemplate × Nat)) (types? : Option Vive.Surface.TypeLookup) : Cursor :=
  {path,tokens := input,typeName? := types?,
   signatureTypes? := Vive.Surface.Frame.Logical.borrowedTypes? input shared selected}

def Tokens (path : String) (file : Option String) (ts : Array Token) (table : Signatures)
    (defaults : PlaceTypes) (qualifier : String) (out : Header) (shared : Array Token := #[])
    (types? : Option Vive.Surface.TypeLookup := none) :=
  ∃ prep, Preparation path ts prep ∧ ∃ norm selected, Substituted prep.tokens table defaults qualifier norm selected ∧
    let input := Vive.Surface.Frame.Logical.InputGroup.prepend shared norm
    ∃ h t, Procedure (exported ts) file ⟨table,defaults⟩ (selected.elim id (·.1.bind))
      (readerStart path input shared.size selected types?) h t ∧
      Finished prep (h.importSlots file (!shared.isEmpty) input selected) out

theorem parseTokens_iff : parseTokens path file ts table defaults qualifier shared types? = .ok result ↔
    Tokens path file ts table defaults qualifier result shared types? := by
  simp only [parseTokens,except_bind_ok_iff,Prod.exists,finish_iff,prepare_iff,substituted_iff,
    parseHeader_iff,finished_iff,Tokens,readerStart,exported]

/-- A shared input outside the signature keeps its complete declaration. -/
theorem bindSlots_shared (sig : SignatureTemplate) (s : Vive.Source.Signature) (f : Vive.Source.Formal) (i : Nat)
    (slot : s.entry[i]? = some (.slot f)) (shared : f.name ∉ sig.names) :
    (sig.bindSlots members true exits s).entry[i]? = some (.slot f) := by
  have known : f ∈ s.formals := List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? slot,rfl⟩
  have listed : f.name ∈ s.formals.map (·.name) := List.mem_map.mpr ⟨_,known,rfl⟩
  simp [SignatureTemplate.bindSlots,Vive.Surface.Frame.TypeNames.mapFrame,slot,
    Std.HashSet.contains_ofList,List.contains_iff_mem,-List.mem_map,listed,shared]

/-- A caller-written mask never acquires the issuer's private operands. -/
theorem importSlots_callerMasks (h : Header) (sig : SignatureTemplate)
    (ts : Array Token) (tail : Nat) (supplied : ts[ts.size-tail]?.any (fun (t : Token) => t.text == "ok")) :
    let bound := h.importSlots file shared ts (some (sig,tail))
    bound.frame.ok = h.frame.ok ∧ bound.frame.err = h.frame.err := by
  cases found : sig.privateSlots? with
  | none => simp [Header.importSlots,found]
  | some grant =>
    obtain ⟨owner,roots⟩ := grant
    cases e : file.any (· != owner) <;> cases q : h.declaration.procedure <;>
      simp [Header.importSlots,found,guard,failure,e,supplied,Header.frame,Vive.Source.Declaration.withFrame,q,
        SignatureTemplate.bindSlots,Vive.Surface.Frame.TypeNames.mapFrame]

theorem importSlots_keeps (h : Header) (proc : h.declaration.procedure = some q) :
    ∃ p, h.importSlots file shared ts sig = {h with declaration := {h.declaration with procedure := some p}} ∧
      p.name = q.name ∧ p.frame.logical = q.frame.logical := by
  unfold Header.importSlots
  dsimp only
  split
  · exact ⟨q,by rw [← proc],rfl,rfl⟩
  · simp only [Vive.Source.Declaration.withFrame,Header.frame,proc,Option.map_some,Option.get!_some]
    exact ⟨_,rfl,rfl,rfl⟩

theorem Tokens.binders (h : Tokens path file ts table defaults qualifier out shared types?) :
    ∃ prep norm selected, Preparation path ts prep ∧ Substituted prep.tokens table defaults qualifier norm selected ∧
      ∃ params, GenericBinder out.declaration.procedure.get!.name params ∧
        out.headers = ⟨table,defaults.bindParams params⟩ ∧
        let s := readerStart path (Vive.Surface.Frame.Logical.InputGroup.prepend shared norm) shared.size selected types?
        out.binders = Vive.Surface.Frame.Logical.headerBinders s (token s).toSite params := by
  obtain ⟨prep,prepared,norm,selected,sub,_,_,proc,done⟩ := h
  refine ⟨prep,norm,selected,prepared,sub,?_⟩
  obtain ⟨q,read,_⟩ := proc.procedure
  obtain ⟨p,eq,name,_⟩ := importSlots_keeps _ read
  rw [eq] at done
  have h := proc.binders
  rw [read] at h
  cases done <;> simpa only [Vive.Surface.Frame.Logical.decorate,Vive.Surface.Frame.Logical.asForeign,Option.get!_some,name] using h

theorem Tokens.headers (h : Tokens path file ts table defaults qualifier out shared types?) :
    ∃ params, GenericBinder out.declaration.procedure.get!.name params ∧
      out.headers = ⟨table,defaults.bindParams params⟩ := by
  obtain ⟨_,_,_,_,_,params,valid,stored,_⟩ := h.binders
  exact ⟨params,valid,stored⟩

theorem Tokens.scope (h : Tokens path file ts table defaults qualifier out shared types?) :
    out.headers.signatures = table ∧ {out.headers.defaults with parameters := defaults.parameters} = defaults := by
  obtain ⟨_,_,stored⟩ := h.headers
  rw [stored]
  refine ⟨rfl,?_⟩
  unfold PlaceTypes.bindParams
  split <;> rfl

theorem Tokens.unique (a : Tokens path file ts table defaults qualifier x) (b : Tokens path file ts table defaults qualifier y) :
    x = y := Except.ok.inj ((parseTokens_iff.mpr a).symm.trans (parseTokens_iff.mpr b))

theorem Tokens.procedure (h : Tokens path file ts table defaults qualifier out shared types?) :
    ∃ q, out.declaration.procedure = some q ∧ out.declaration.header.file = file := by
  obtain ⟨_,_,_,_,_,_,_,proc,posted⟩ := h
  obtain ⟨_,yes,source,_,_⟩ := proc.procedure
  obtain ⟨p,eq,_⟩ := importSlots_keeps _ yes
  rw [eq] at posted
  exact ⟨p,posted.keeps.1,posted.site.1.trans source⟩

def Checked (defaults : PlaceTypes) (h : Header) :=
  ∃ q, h.declaration.procedure = some q ∧
    ((Frames.InputModes h.inputs ∧ h.outputs = [] ∧ h.failure = [] ∧ h.expression = #[]) ∨
      ∃ ps u v, Declared defaults u ps v ∧ Legal (ps.schema defaults) ∧
        h.inputs = (ps.schema defaults).inputs ∧ h.outputs = ps.outputs ∧ h.failure = ps.failure.map Prod.fst ∧
        q.frame.logical = some (contract ps))

theorem Tokens.checked (h : Tokens path file ts table defaults qualifier out shared types?) :
    ∃ prep norm selected, Preparation path ts prep ∧ Substituted prep.tokens table defaults qualifier norm selected ∧
      Checked ((selected.elim id (·.1.bind)) out.headers.defaults) out := by
  obtain ⟨prep,valid,norm,selected,sub,val,_,proc,posted⟩ := h
  refine ⟨prep,norm,selected,valid,sub,?_⟩
  obtain ⟨q,yes,h⟩ := proc.contract
  obtain ⟨r,eq,_,logical⟩ := importSlots_keeps val yes
  rw [eq] at posted
  have scope : out.headers.defaults = val.headers.defaults := by
    cases posted <;> rfl
  rw [scope]
  obtain ⟨p,i,o,e,expr⟩ := posted.keeps
  unfold Checked
  rw [p,i,o,e,expr]
  refine ⟨r,rfl,?_⟩
  rw [logical]
  exact h

def Source (path : String) (file : Option String) (line : Nat) (text : String) (table : Signatures)
    (defaults : PlaceTypes) (qualifier : String) (out : Header) :=
  ∃ ts, Scanned path line text ts ∧ Tokens path file ts table defaults qualifier out

theorem header_iff : header path file line text table defaults qualifier = .ok h ↔
    Source path file line text table defaults qualifier h := by
  simp only [header,except_bind_ok_iff,Grammar.Lexer.lex_ok_iff,parseTokens_iff,Source,Scanned]

theorem Source.checked (h : Source path file line text table defaults qualifier out) :
    ∃ ts prep norm selected, Scanned path line text ts ∧ Preparation path ts prep ∧
      Substituted prep.tokens table defaults qualifier norm selected ∧
      Checked ((selected.elim id (·.1.bind)) out.headers.defaults) out := by
  obtain ⟨ts,scan,tokens⟩ := h
  obtain ⟨prep,norm,selected,valid,sub,read⟩ := tokens.checked
  exact ⟨ts,prep,norm,selected,scan,valid,sub,read⟩

theorem Source.unique (x : Source path file line text table defaults qualifier a)
    (y : Source path file line text table defaults qualifier b) : a = b :=
  Except.ok.inj ((header_iff.mpr x).symm.trans (header_iff.mpr y))

end ViveProofs.Parser.Headers
