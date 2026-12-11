-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Declarations

/-! Source tooling observes the parsed syntax directly. A span contains its first and last
    authored tokens, including delimiters; a site uses one-based Unicode character columns. -/
namespace Vive.Surface.SyntaxJson
open Lean

def site (s : Site) : Json := Json.mkObj [("line",toJson s.line),("column",toJson s.column)]

def token (t : Token) : Json :=
  (site t.toSite).setObjVal! "text" (toJson t.text)

def span (s : Token × Token) : Json := .arr #[token s.1,token s.2]

private def tokens (ts : Array Token) : Json := .arr (ts.map token)

private def optional (f : α → Json) (x : Option α) : Json := (x.map f).getD .null

private def object (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("kind",toJson kind) :: fields)

private def ty : TypeRef → Json
  | .named t => object "named" [("name",token t)]
  | .host t => object "host" [("name",token t)]
  | .result a b => object "result" [("ok",token a),("err",token b)]

private def located (kind : String) (s : Site) (fields : List (String × Json)) : Json :=
  object kind (("site",site s) :: fields)

mutual
  partial def expression (heads : StatementHeads) (e : Expr) : Json :=
    let node := fun k => located k e.site
    match e with
    | .literal _ n => node "literal" [("value",toJson n)]
    | .boolean _ b => node "boolean" [("value",toJson b)]
    | .name n => node "name" [("name",token n)]
    | .unary op a => node "unary" [("op",token op),("arg",expression heads a)]
    | .binary op a b => node "binary" [("op",token op),("lhs",expression heads a),("rhs",expression heads b)]
    | .call n args => node "call" [("name",token n),("args",.arr (args.map (expression heads)))]
    | .field root n => node "field" [("root",expression heads root),("name",token n)]
    | .index root _ i => node "index" [("root",expression heads root),("position",expression heads i)]
    | .window root _ l r => node "window" [("root",expression heads root),("first",expression heads l),("stop",expression heads r)]
    | .propagate _ a => node "propagate" [("arg",expression heads a)]
    | .matchValue _ value arms => node "matchValue" [
        ("value",expression heads value),("arms",.arr <| arms.map fun (tag,names,arrow,value) =>
          Json.mkObj [("tag",token tag),("names",tokens names),("arrow",token arrow),("value",expression heads value)])]
    | .spawn n body => node "spawn" [("group",token n),("body",statements heads body)]
    | .awaitTask _ a => node "await" [("arg",expression heads a)]

  partial def statement (heads : StatementHeads) (s : Stmt) : Json :=
    let startSite := (heads[(s.site.line,s.site.column)]?.map (·.toSite)).getD s.site
    let node := fun k => located k startSite
    match s with
    | .bind n annot v => node "bind" [("name",token n),("annotation",optional token annot),("value",expression heads v)]
    | .assign n v => node "assign" [("name",token n),("value",expression heads v)]
    | .assignField n f v => node "assignField" [("name",token n),("field",token f),("value",expression heads v)]
    | .store n i v => node "store" [("name",token n),("index",expression heads i),("value",expression heads v)]
    | .ret _ v => node "ret" [("value",optional (expression heads) v)]
    | .branch c yes no => node "branch" [("condition",expression heads c),("yes",statements heads yes),("no",statements heads no)]
    | .loop c body => node "loop" [("condition",expression heads c),("body",statements heads body)]
    | .count n e body => node "count" [("name",token n),("bound",expression heads e),("body",statements heads body)]
    | .transfer t => node "transfer" [("token",token t)]
    | .matchValue _ v arms =>
      let jsonArms := arms.map fun (tag,names,body) =>
        Json.mkObj [("tag",token tag),("names",tokens names),("body",statements heads body)]
      node "match" [("value",expression heads v),("arms",.arr jsonArms)]
    | .patternBind tag ns v f => node "patternBind" [("tag",token tag),("names",tokens ns),("value",expression heads v),("failure",statements heads f)]
    | .unpack _ ns v => node "unpack" [("names",tokens ns),("value",expression heads v)]
    | .capture n v => node "capture" [("name",token n),("value",expression heads v)]
    | .taskScope n body => node "scope" [("group",token n),("body",statements heads body)]
    | .usingOwner p n v => node "using" [("policy",token p),("name",token n),("value",expression heads v)]

  partial def statements (heads : StatementHeads) (ss : Array Stmt) : Json := .arr (ss.map (statement heads))
end

private def fnBody (heads : StatementHeads) : FunctionBody → Json
  | .statements ss => object "statements" [("statements",statements heads ss)]
  | .framed p lines => object "framed" [("name",toJson p.name),("operations",toJson (lines.map (·.words)))]
  | .signature => object "signature" []
  | .provider n args => object "provider" [("target",token n),("args",tokens args)]
  | .forwarding n bindings => object "forwarding" [("target",token n),("bindings",.arr <|
      bindings.map fun (formal,v) => Json.mkObj [("formal",token formal),("value",expression heads v)])]
  | .operation ts => object "operation" [("tokens",tokens ts)]

private def param (p : ParamDecl) : Json :=
  Json.mkObj <| [("name",token p.name),("mode",toJson p.mode.spelling),("type",optional ty p.type)] ++
    p.origin.toList.map fun parent => ("origin",token parent)

private def exitDecl (e : ExitDecl) : Json :=
  Json.mkObj [("edge",token e.edge),("live",tokens e.live),("tag",token e.tag),("payload",tokens e.payload)]

def declaration (heads : StatementHeads) (d : Decl) : Json :=
  let common := [("name",token d.name),("public",toJson d.isPublic),("span",span d.span),("bodySpan",optional span d.bodySpan)]
  let decl := fun kind (fields : List (String × Json)) => object kind (common ++ fields)
  match d.value with
  | .domain a b => decl "domain" [("low",toJson a),("high",toJson b)]
  | .record fs => decl "record" [("fields",.arr <|
      fs.map fun (n,t) => Json.mkObj [("name",token n),("type",ty t)])]
  | .sum vs => decl "sum" [("variants",.arr <|
      vs.map fun (n,ts) => Json.mkObj [("tag",token n),("payload",.arr (ts.map ty))])]
  | .resource f => decl "resource" [("finalizer",optional token f)]
  | .function f =>
    let parameters := if f.typeParameters.isEmpty then [] else [("type_parameters",tokens f.typeParameters)]
    decl "function" (parameters ++ [("params",.arr (f.params.map param)),("result",optional ty f.result),
      ("effects",optional tokens f.effects),("exits",.arr (f.exits.map exitDecl)),("body",fnBody heads f.body)])
  | .implements ns ss => decl "implements" [("params",tokens ns),("body",fnBody heads (.statements ss))]
  | .projection ns t => decl "projection" [("members",tokens ns),("result",ty t)]

def tree (m : ParsedModule) : Json :=
  Json.mkObj [("module",token m.name),("imports",.arr <|
    m.imports.map fun i => Json.mkObj [("path",token i.path),("alias",token i.alias)]),
    ("declarations",.arr (m.declarations.map (declaration m.statementHeads)))]

def parseTree (path source : String) : Except String Json := tree <$> parseModule path source

def lexed (path source : String) : Except String Json := tokens <$> lex path source 1

/-- A stable scheme header describes required relationships, not checked body
    instances or optimizer summaries. Source graph identity governs body reuse. -/
def numericScheme (decl : Decl) (resolve : TypeRef → String := TypeRef.spelling) : Json := Id.run do
  let .function fn := decl.value | return .null
  -- A semantic API can normalize fixed inputs. Under [Bool], the
  -- spelling bool must still distinguish an intrinsic from the binder.
  let spell := fun ref : TypeRef =>
    let fixed := resolve ref
    if fn.typeParameters.any (fun t => t.text == ref.spelling || t.text == fixed) then ref.spelling else fixed
  return Json.mkObj [("type_parameters",.arr <| fn.typeParameters.map fun t =>
      .arr #[toJson t.text,toJson "NumericDomain"]),
    ("parameters",.arr <| fn.params.map fun p =>
      .arr #[toJson p.name.text,toJson (p.type.map spell |>.getD "")]),
    ("result",toJson (fn.result.map spell |>.getD "")),
    ("checking",toJson "per-closed-instance"),("surface_only",toJson true)]

end Vive.Surface.SyntaxJson
