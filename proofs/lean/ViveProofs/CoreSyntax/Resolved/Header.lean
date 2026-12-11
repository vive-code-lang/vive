-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Arguments
import ViveProofs.CoreSyntax.Resolved.Promises
import ViveProofs.CoreSyntax.Header.Dispatch
import ViveProofs.CoreSyntax.Types.Declaration
import ViveProofs.CoreSyntax.Types.Resolve

/-!
# Physical signature resolution (VC-003, VC-005, VC-012)

The source grammar identifies a declaration and both exits. Given the
type resolver, parsed procedure name and the imported grant rules, this
specifies the resulting Core header. Arguments retain their positions,
ownership and loan origins. Each exit is the ordered list of its live
formals. Control flow and the body still need to satisfy the contract.
-/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.Source (Signature Formal)
open Vive.Frontend.Header (Resolve distinct)
open CoreSyntax.Header (bind_iff)

private def table (args : List Slot) :=
  args.foldr (fun arg t => t.insert arg.name arg) ({} : Std.HashMap String Slot)

private theorem table_cons (s : Slot) (args : List Slot) :
    table (s :: args) = (table args).insert s.name s := rfl

private theorem slot_at (args : List Slot) (name : String) :
    (table args)[name]? = findArg args name := by
  induction args with
  | nil => simp [table,findArg]
  | cons x xs ih =>
    by_cases same : x.name = name <;> simp [same,table_cons,Std.HashMap.getElem?_insert,ih,findArg,List.find?_cons]

private theorem member (args : List Slot) (name : String) :
    name ∈ table args ↔ name ∈ args.map (·.name) := by
  induction args with
  | nil => simp [table]
  | cons x xs ih =>
    simp only [table_cons,Std.HashMap.mem_insert,beq_iff_eq,ih,List.map_cons,List.mem_cons]
    rw [eq_comm (a := x.name)]

private theorem count (args : List Slot) :
    (table args).size ≤ args.length ∧ ((table args).size = args.length ↔ (args.map (·.name)).Nodup) := by
  induction args with
  | nil => simp [table]
  | cons x xs ih =>
    rw [table_cons,Std.HashMap.size_insert]
    simp only [List.length_cons,List.map_cons,List.nodup_cons,member]
    split <;> simp_all <;> omega

theorem byName_iff : Vive.Frontend.Header.byName args = .ok lookup ↔
    (args.map (·.name)).Nodup ∧ findArg args = lookup := by
  unfold Vive.Frontend.Header.byName
  change (if (table args).size == args.length then Except.ok (fun name => (table args)[name]?)
    else Except.error "duplicate argument name") = .ok lookup ↔ _
  have eq := funext (slot_at args)
  simp only [eq, beq_iff_eq,(count args).2]
  split <;> simp_all

def Defaults (s : Signature) (args : List Slot) :=
  ∀ row ∈ (s.logical.bind (·.defaults?)).getD [], Vive.Frontend.Header.defaultFits (findArg args) row

theorem defaults_iff : Vive.Frontend.Header.checkDefaults s (findArg args) = .ok () ↔ Defaults s args := by
  unfold Vive.Frontend.Header.checkDefaults Defaults
  cases s.logical.bind (·.defaults?) with
  | none => simp [pure, Except.pure]
  | some values =>
    cases found : values.find? (!Vive.Frontend.Header.defaultFits (findArg args) ·) with
    | none => simpa [found, pure, Except.pure] using List.find?_eq_none.mp found
    | some row =>
      simp only [found, throw, Option.getD_some, reduceCtorEq, false_iff]
      intro all
      have := all row (List.mem_of_find?_eq_some found)
      have conflict := List.find?_some found
      simp_all

structure Contract (resolve : Resolve) (imports : List Vive.Std.Library) (loc file name : String)
    (private_ : Bool) (s : Signature) (n : ProcedureName) (p : Proc) : Prop where
  declaration : declaredProc name = .ok n
  inputs : Arguments resolve n.params loc s s.formals p.args
  defaults : Defaults s p.args
  unique : (p.args.map (·.name)).Nodup
  success : Outputs resolve n.params p.args s.entry s.ok p.yes
  refusal : Outputs resolve n.params p.args s.entry s.err p.no
  grants : Vive.Frontend.parseCapabilities imports s = .ok p.capabilities
  result : p = {
    name := n.name, params := n.params, keyParams := n.keyParams, orderParams := n.orderParams,
    floatFamily := n.floatFamily, isPrivate := private_, origin := file, location := loc,
    valueInputs := (s.formals.filter (·.byValue)).map (·.name), requiredReadOnly := s.requiredReadOnly,
    imports, capabilities := p.capabilities, args := p.args, yes := p.yes, no := p.no,
    locals := [], labels := [], body := #[] }

theorem distinct_iff : distinct kind names = .ok () ↔ names.Nodup := by
  rw [← allDistinct_iff]
  cases eq : Vive.allDistinct names <;> simp [distinct, eq, pure, Except.pure, throw]

theorem read_iff : Vive.Frontend.Header.read resolve imports loc file name private_ s = .ok p ↔
    ∃ n, Contract resolve imports loc file name private_ s n p := by
  unfold Vive.Frontend.Header.read
  simp only [bind_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨n,decl,args,inputs,lookup,index,⟨⟩,fits,yes,ok,no,err,caps,grants,rfl⟩
    obtain ⟨uniq,rfl⟩ := byName_iff.mp index
    exact ⟨n,decl,arguments_iff.mp inputs,defaults_iff.mp fits,uniq,exitNames_iff.mp ok,exitNames_iff.mp err,grants,rfl⟩
  · rintro ⟨n,c⟩
    exact ⟨n,c.declaration,p.args,arguments_iff.mpr c.inputs,_,byName_iff.mpr ⟨c.unique,rfl⟩,(),defaults_iff.mpr c.defaults,
      p.yes,exitNames_iff.mpr c.success,p.no,exitNames_iff.mpr c.refusal,p.capabilities,c.grants,c.result.symm⟩

namespace Contract
variable (h : Contract resolve imports loc file name private_ s n p)
include h

/-- The generic parameter roles in the finished header derive from
    the procedure's physical name and bound annotations. -/
theorem parameters : Types.Declaration name ⟨p.name,p.params,p.keyParams,p.orderParams,p.floatFamily⟩ := by
  rw [h.result]
  exact Types.declaredProc_iff.mp h.declaration

theorem formals :
    (p.args.map (·.name)) = (s.formals.map (·.name)) ∧ (s.formals.map (·.name)).Nodup :=
  ⟨h.inputs.names,h.inputs.names ▸ h.unique⟩

theorem argument {i : Nat} (at_ : s.formals[i]? = some f) :
    ∃ a, p.args[i]? = some a ∧ a.name = f.name ∧ a.live = f.live ∧ a.brand = f.brand ∧
      a.binding = binding f ∧ ∀ n ∈ a.roots, Header.Name n := by
  obtain ⟨a,at_,arg⟩ := h.inputs.atIndex at_
  obtain ⟨name,live,brand,mode,_⟩ := arg.roles
  exact ⟨a,at_,name,live,brand,mode,arg.origins⟩

theorem exits (ok : Bool) :
    Outputs resolve n.params p.args s.entry (if ok then s.ok else s.err) (if ok then p.yes else p.no) := by
  cases ok
  · exact h.refusal
  · exact h.success

/-- An explicit result annotation pins the loan to the declared root
    or roots. The corresponding formal is live on this specific exit. -/
theorem origin {spelling result : String} (ok : Bool) (source : LoanOrigin String)
    (written : token ∈ (if ok then s.ok else s.err).tokens s.entry)
    (formal : token.startsWith "@" = false) (typed : ResultToken token result (some kind))
    (value : kind ≠ "vacant") (loan : Annotation kind spelling (some source)) :
    ∃ a ∈ p.args, a.name = result ∧ a.origins = some source ∧
      resolve p.params spelling = .ok a.ty ∧ p.liveOnExit ok a := by
  obtain ⟨live,a,member,name,origin,ty⟩ := (h.exits ok).origin written formal typed value loan
  refine ⟨a,member,name,origin,?_,?_⟩
  · have params := congrArg Proc.params h.result
    rw [params]
    exact ty
  · simpa [Proc.liveOnExit, name] using live

end Contract

/-- When the declaration is read in its module type scope, each
    indexed formal has a type derived from its argument spelling. -/
theorem Contract.typedAt (scope : TypeScope) (h : Contract scope.resolve imports loc file name private_ s n p)
    {i : Nat} (at_ : s.formals[i]? = some f) :
    ∃ a raw, p.args[i]? = some a ∧ Annotation (spelling s f) raw a.origins ∧ Types.Denotes scope p.params raw a.ty := by
  obtain ⟨slot,hit,raw,ty,origins,ann,read,_,eq⟩ := h.inputs.atIndex at_
  have params : p.params = n.params := congrArg Proc.params h.result
  refine ⟨slot,raw,hit,?_,?_⟩
  · rw [eq]; exact ann
  · rw [params,eq]; exact (Types.resolve_iff _).mp read

/-- Compose both production header stages at a tokenized physical line.
    Frame declarations with lexical expansion start after that expansion.
    The resolver and imports are supplied by the module scope. -/
theorem from_line {d : Vive.Source.Declaration} (normal : d.words.head? ≠ some "foreign")
    (boundary : LineBoundary text first stop)
    (read : d.header.words = Vive.Source.lineTokens ⟨text,⟨first⟩,⟨stop⟩⟩) :
    (do let raw ← d.parseProcedure
        Vive.Frontend.Header.read resolve imports loc file raw.name d.isPrivate raw.frame) = .ok p ↔
      ∃ ts raw name, Tokens text stop first ts ∧ Header.Physical (ts.map (Token.text text)) raw ∧
        Contract resolve imports loc file raw.name d.isPrivate raw.frame name p := by
  rw [bind_iff]
  simp only [Header.parse_line_iff normal boundary read, read_iff]
  constructor
  · rintro ⟨raw,⟨ts,lex,header⟩,n,contract⟩
    exact ⟨ts,raw,n,lex,header,contract⟩
  · rintro ⟨ts,raw,n,lex,header,c⟩
    exact ⟨raw,⟨ts,lex,header⟩,n,c⟩

/-- A complete character grammar for the ordinary header at an aligned
    physical line. Type resolution and grant admission use the supplied
    lexical scope. The declaration carries the direct physical tokens. -/
theorem from_source {d : Vive.Source.Declaration} (normal : d.words.head? ≠ some "foreign")
    (cursor : Text.Suffix text first source)
    (input : d.header.words = Vive.Source.lineTokens ⟨text,⟨first⟩,⟨Vive.Source.lineEnd text first⟩⟩) :
    (do let raw ← d.parseProcedure
        Vive.Frontend.Header.read resolve imports loc file raw.name d.isPrivate raw.frame) = .ok p ↔
      ∃ part rest words raw name, Unicode.FirstLine source part rest ∧ Unicode.Sentence part words ∧
        Header.Physical words raw ∧ Contract resolve imports loc file raw.name d.isPrivate raw.frame name p := by
  rw [bind_iff]
  simp only [Header.physical_iff normal,read_iff]
  constructor
  · rintro ⟨raw,header,name,contract⟩
    obtain ⟨part,rest,first,lex⟩ := (Unicode.lineWords_iff cursor).mp input.symm
    exact ⟨part,rest,_,raw,name,first,lex,header,contract⟩
  · rintro ⟨part,rest,words,raw,name,first,lex,header,contract⟩
    have eq := input.trans ((Unicode.lineWords_iff cursor).mpr ⟨part,rest,first,lex⟩)
    exact ⟨raw,eq.symm ▸ header,name,contract⟩

/-- A raw physical header, including a trusted provider's procedure frame,
    resolves to this Core signature under the supplied name and grant scope.
    The provider contract itself is given by `Header.foreignBinding_iff`. -/
theorem declared_source {d : Vive.Source.Declaration} (uncached : d.procedure = none)
    (cursor : Text.Suffix text first source)
    (input : d.header.words = Vive.Source.lineTokens ⟨text,⟨first⟩,⟨Vive.Source.lineEnd text first⟩⟩) :
    (do let raw ← d.parseProcedure
        Vive.Frontend.Header.read resolve imports loc file raw.name d.isPrivate raw.frame) = .ok p ↔
      ∃ raw private_ name, Header.SourceHeader source raw private_ ∧
        Contract resolve imports loc file raw.name private_ raw.frame name p := by
  rw [bind_iff]
  simp only [← Header.parse_source_iff uncached cursor input,read_iff]
  constructor
  · rintro ⟨raw,header,name,contract⟩
    exact ⟨raw,_,name,⟨header,rfl⟩,contract⟩
  · rintro ⟨raw,_,name,⟨header,rfl⟩,contract⟩
    exact ⟨raw,header,name,contract⟩

end ViveProofs.CoreSyntax.Resolved
