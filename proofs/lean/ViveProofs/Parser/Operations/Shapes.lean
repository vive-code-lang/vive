-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.Declaration
import ViveProofs.Parser.Qualified

/-! The operation productions used by the S0 reader. Qualification
and terminal conditions are properties of the parsed action tree.
The role elaborator validates them when selecting the provider and
building its two continuations. -/
namespace ViveProofs.Parser.Operations
open Vive.Surface (Token)
open Vive.Surface.Operations (Action)
open Vive.Surface.Operations.Reader (terminal)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref optional many)
open Declarations (parensShape)
local infixr:60 " ⋅ " => Rule.seq

def Provider (t : Token) := ∃ name, t.text.splitOn "." = ["core",name]
def Callee (t : Token) := Provider t ∨ ∃ name, t.text.splitOn "." = [name]

mutual
  inductive ValidAction : Action → Prop
    | local_ : ValidAction (.localWord n v)
    | drop : ValidAction (.drop s n)
    | exchange : ValidAction (.exchange s n i v)
    | finish : ValidAction (.finish s edge values)
    | forward (target : Callee t) : ValidAction (.forward t args)
    | call (target : Callee t) (first : ValidBody yes.toList)
        (second : ∀ xs, no = some xs → ValidBody xs.toList) : ValidAction (.call t args yes no both)

  inductive ValidBody : List Action → Prop
    | last (final_ : terminal a) (valid : ValidAction a) : ValidBody [a]
    | before (early : ¬terminal a) (valid : ValidAction a) (rest : ValidBody xs) : ValidBody (a :: xs)
end

def ValidArm (xs : Option (Array Action)) := ∀ body, xs = some body → ValidBody body.toList

structure ValidDeclaration (d : Parsed) : Prop where
  provider : Provider d.target
  success : ValidArm d.ok
  refusal : ValidArm d.err

namespace Shapes

def id_ := Rule.token "IDENT"
def int := Rule.token "INT"
def dot := literal "."
def primary := literal "core" ⋅ dot ⋅ id_
def target := optional (literal "core" ⋅ dot) ⋅ id_
def pair := id_ ⋅ dot ⋅ id_
def role := id_ ⋅ literal ":" ⋅ id_
def word := id_ ⋅ literal ":" ⋅ int
def inputs := id_ ⋅ literal ":" ⋅ pair ⋅ literal "(" ⋅ id_ ⋅ literal ")"
def local_ := id_ ⋅ literal ":=" ⋅ int ⋅ literal ";"
def drop := literal "drop" ⋅ literal "(" ⋅ id_ ⋅ literal ")" ⋅ literal ";"
def exchangeArgs := literal "(" ⋅ id_ ⋅ literal "," ⋅ int ⋅ literal "," ⋅ id_ ⋅ literal ")" ⋅ literal "else" ⋅ literal "{" ⋅ literal "}"
def exchange := literal "exchange" ⋅ exchangeArgs

def args := parensShape (ref "role-binding")
def call := target ⋅ args
def ret := literal "return" ⋅ parensShape (ref "operation-result") ⋅ literal ";"
def branches (name : String) := ref name ⋅ literal "else" ⋅ ref name
def shared := call ⋅ literal "both" ⋅ ref "operation-body"
def split := call ⋅ branches "operation-body"
def final_ := Rule.alt (ref "operation-return") (ref "operation-call")
def braced (body : Rule) := literal "{" ⋅ body ⋅ literal "}"
def steps := many (ref "operation-action") ⋅ final_
def transfer := literal "return" ⋅ ref "lexical-call" ⋅ literal ";"
def edge (w : String) := literal "return" ⋅ literal w ⋅ parensShape id_ ⋅ literal ";"
def lexCall := ref "lexical-call" ⋅ branches "lexical-body"
def lexChoices := [transfer,edge "ok",edge "err",lexCall]

def refusal := literal "else" ⋅ ref "operation-body"
def ordinary (cont : Rule) := id_ ⋅ literal "=" ⋅ primary ⋅ parensShape (ref "word-binding") ⋅ cont
def lexical := id_ ⋅ parensShape (ref "incoming-role") ⋅ literal "=" ⋅ primary ⋅
  parensShape (ref "word-binding") ⋅ branches "lexical-body"
def public_ (kind : String) := optional (literal "pub") ⋅ ref kind

def arguments : Rules := [
  ("role-binding",role), ("word-binding",word), ("incoming-role",inputs),
  ("operation-result",id_), ("operation-result",role), ("operation-result",word)]

def acts : Rules := [
  ("operation-action",local_), ("operation-action",drop), ("operation-action",exchange),
  ("lexical-call",call), ("operation-return",ret), ("operation-call",shared), ("operation-call",split),
  ("operation-body",braced steps)] ++ lexChoices.map (fun r => ("lexical-body",braced r))

def variants := [ref "operation-body",refusal,branches "operation-body"]

def declarations : Rules := [
  ("declaration",public_ "operation-body-decl"), ("declaration",public_ "lexical-operation-decl"),
  ("lexical-operation-decl",lexical)] ++ variants.map (fun r => ("operation-body-decl",ordinary r))

end Shapes

def operationShapes := Shapes.arguments ++ (Shapes.acts ++ Shapes.declarations)

theorem shape_parts (h : Supplies g operationShapes) :
    Supplies g Shapes.arguments ∧ Supplies g Shapes.acts ∧ Supplies g Shapes.declarations := by
  simpa only [operationShapes,Grammar.supplies_append] using h

theorem path_pair (target : Path s n t) (plain : PlainNames s) (parts : n.text.splitOn "." = [a,b]) :
    Syntax g Shapes.pair s t := by
  obtain ⟨_,first,dot,_,second,rfl⟩ := target.pair plain parts
  exact (Syntax.ident first).seq ((Syntax.literal dot).seq (Syntax.ident second))

theorem provider (target : Path s n t) (plain : PlainNames s) (ok : Provider n) : Syntax g Shapes.primary s t := by
  obtain ⟨_,parts⟩ := ok
  obtain ⟨core,_,dot,_,second,rfl⟩ := target.pair plain parts
  exact (Syntax.literal core).seq ((Syntax.literal dot).seq (Syntax.ident second))

theorem callee (target : Path s n t) (plain : PlainNames s) (ok : Callee n) : Syntax g Shapes.target s t := by
  rcases ok with ⟨_,parts⟩ | ⟨_,parts⟩
  · obtain ⟨core,_,dot,_,second,rfl⟩ := target.pair plain parts
    exact ((Syntax.literal core).seq (Syntax.literal dot)).present.seq (Syntax.ident second)
  · obtain ⟨_,name,rfl⟩ := target.single plain parts
    exact Syntax.absent.seq (Syntax.ident name)

theorem Word.syntax (num : Word s val t) : Syntax g Shapes.int s t := by
  cases num with
  | bounded _ int_ => exact Syntax.lexical ((Grammar.Lexical.integer_iff _).mpr ⟨_,int_⟩)

theorem Role.syntax (h : Role s p t) (rules : Supplies g Shapes.arguments) (plain : PlainNames s) :
    Syntax g (ref "role-binding") s t := by
  obtain ⟨name,sep,value⟩ := h
  exact ((name.syntax plain).seq ((Syntax.literal sep).seq (value.syntax (plain.span name.span).advance))).grant
    (rules "role-binding" Shapes.role (by simp [Shapes.arguments]))

theorem Bound.syntax (h : Bound s p t) (rules : Supplies g Shapes.arguments) (plain : PlainNames s) :
    Syntax g (ref "word-binding") s t := by
  obtain ⟨name,sep,value,_⟩ := h
  exact ((name.syntax plain).seq ((Syntax.literal sep).seq value.syntax)).grant
    (rules "word-binding" Shapes.word (by simp [Shapes.arguments]))

theorem Incoming.syntax (h : Incoming s p t) (rules : Supplies g Shapes.arguments) (plain : PlainNames s) :
    Syntax g (ref "incoming-role") s t := by
  obtain ⟨name,colon,sel,two,op,anchor,cl⟩ := h
  have start := (plain.span name.span).advance
  have pair := path_pair (g := g) sel start two
  have arg := anchor.syntax (g := g) (start.span sel.span.1).advance
  exact ((name.syntax plain).seq ((Syntax.literal colon).seq
    (pair.seq ((Syntax.literal op).seq (arg.seq (Syntax.literal cl)))))).grant
      (rules "incoming-role" Shapes.inputs (by simp [Shapes.arguments]))

theorem ResultRole.syntax (h : ResultRole s r t) (rules : Supplies g Shapes.arguments) (plain : PlainNames s) :
    Syntax g (ref "operation-result") s t := by
  cases h with
  | same name => exact (name.syntax plain).grant (rules "operation-result" Shapes.id_ (by simp [Shapes.arguments]))
  | fromRole name colon _ n =>
    exact ((name.syntax plain).seq ((Syntax.literal colon).seq (n.syntax (plain.span name.span).advance))).grant
      (rules "operation-result" Shapes.role (by simp [Shapes.arguments]))
  | fromWord name colon num =>
    exact ((name.syntax plain).seq ((Syntax.literal colon).seq num.syntax)).grant
      (rules "operation-result" Shapes.word (by simp [Shapes.arguments]))

theorem BoundRoles.syntax (args : BoundRoles s names t) (rules : Supplies g Shapes.arguments) (plain : PlainNames s) :
    Syntax g Shapes.args s t := args.1.syntax (fun a => a.span) (fun a => a.syntax rules) plain

theorem BoundWords.syntax (args : BoundWords s names t) (rules : Supplies g Shapes.arguments) (plain : PlainNames s) :
    Syntax g (parensShape (ref "word-binding")) s t := args.1.syntax (fun a => a.span) (fun a => a.syntax rules) plain

theorem IncomingRoles.syntax (args : IncomingRoles s names t) (rules : Supplies g Shapes.arguments) (plain : PlainNames s) :
    Syntax g (parensShape (ref "incoming-role")) s t := args.1.syntax (fun a => a.span) (fun a => a.syntax rules) plain

end ViveProofs.Parser.Operations
