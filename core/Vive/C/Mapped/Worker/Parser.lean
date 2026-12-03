-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Expressions
import Vive.C.Mapped.Worker.Types
import Vive.C.Scalar.Header.WordHelper

namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)

private def comparison (vs : Vars) (e : Scalar.Expr) : Option Test := do
  let .binary op x y := e | none
  let cmp ← match op with
    | .eq => some Vive.Core.IR.Cmp.eq
    | .lt => some .lt
    | .le => some .le
    | _ => none
  let a ← operand vs x
  let b ← operand vs y
  if let (.eq,.reg i,.reg j) := (cmp,a,b) then
    if vs.type? i == some .flag then return .flagEq i j
  return .cmp cmp a b

private def extent (vs : Vars) : Scalar.Expr → Option Nat
  | .load (.outer (.field p "len")) => vs.id? p
  | _ => none

private def text (vs : Vars) (ts : Tokens) : Option (Test × Tokens) := do
  let (lens,.symbol "&&" :: .symbol "(" :: .symbol "!" :: ts) := ts.span (· != .symbol "&&") | none
  let (.binary .eq x y,[]) ← Scalar.Parser.expression {} lens | none
  let a ← extent vs x
  let b ← extent vs y
  let (size,.symbol "||" :: .symbol "!" :: .name "memcmp" :: .symbol "(" :: ts) := ts.span (· != .symbol "||") | none
  let (n,[]) ← part vs "len" size | none
  let (first,.symbol "," :: ts) ← part vs "data" ts | none
  let (other,.symbol "," :: ts) ← part vs "data" ts | none
  let (count,.symbol ")" :: .symbol ")" :: .symbol ")" :: rest) ← part vs "len" ts | none
  guard (a == n && a == first && b == other && a == count)
  return (.equal a b,rest)

private def branch (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  if let some (test,tail) := text vs ts then
    let (y,tail) ← Scalar.Parser.jump tail
    let (n,tail) ← Scalar.Parser.jump tail
    return (.branch test y n,tail)
  let (test,.symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (target,ts) ← Scalar.Parser.jump ts
  if let .unary .logicalNot (.binary .lt idx size) := test then
    let (dst,.item src elem i,next,rest) ← assign vs ts | none
    guard ((← operand vs idx) == i && (← extent vs size) == src)
    return (.get dst src elem i next target,rest)
  let (other,rest) ← Scalar.Parser.jump ts
  return (.branch (← comparison vs test) target other,rest)

/-- Passing a restricted pointer by name forwards the borrowed cell.
Taking the address of a local or of *param has the same interpretation. -/
private def actual (vs : Vars) (a : Scalar.Actual) : Option Actual := do
  if let some i := vs.id? a.place then return ⟨i,a.pointer⟩
  guard (!a.pointer)
  let i ← vs.id? (.deref a.place)
  return ⟨i,true⟩

private def invoke (vs : Vars) (site : Scalar.Invocation) : Option Block := do
  return .call ⟨site.symbol,← site.args.mapM (actual vs),site.yes,site.no⟩

private def aggregate (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  let (f,tail) ← Scalar.Parser.fragment ts
  let op ← transfer vs f
  guard (op.typed vs)
  return (.product op f.next,tail)

def block (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  if let some (site,rest) := Scalar.Parser.invocation ts then
    return (← invoke vs site,rest)
  match ts with
  | .symbol "{" :: _ => do
    let (f,rest) ← Scalar.Parser.fragment ts
    return (.fragment f,rest)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => return (.ret true,rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => return (.ret false,rest)
  | .name "if" :: .symbol "(" :: ts => branch vs ts
  | _ =>
    if let some (target,rest) := Scalar.Parser.jump ts then return (.jump target,rest)
    if vs.any (fun v => v.ty matches .product ..) then
      if let some res := aggregate vs ts then return res
    let (dst,rhs,next,rest) ← assign vs ts
    return (.assign dst rhs next,rest)

/-- A structured scalar loop may be called from a product-bearing
worker. Read its normalized control flow through the scalar parser,
retaining the original variable declarations and helper references. -/
private def scalarVariable (v : Scalar.Variable) (i : Nat) : Option Variable := do
  let ty ← if v.ty = .u64 then some CType.word else if v.ty = .boolean then some .flag else none
  return ⟨i,v.name,ty,v.pointer⟩

private def convert (vs : Vars) : Scalar.Block → Option Block
  | .ret flag => some (.ret flag)
  | .call site => invoke vs site
  | .transfer ⟨[],[],dst⟩ => some (.jump dst)
  | .transfer ⟨[],[.branch e yes],no⟩ => do return .branch (← comparison vs e) yes no
  | .transfer ⟨[],[.assign (.outer p) e],next⟩ => do
    let dst ← vs.id? p
    return .assign dst (← ordinary vs (← vs.type? dst) e) next
  | .transfer f => some (.fragment f)

private def fromScalar (w : Scalar.Worker) : Option Function := do
  let params ← w.params.zipIdx.mapM fun (v,i) => scalarVariable v i
  let locals ← w.locals.mapM fun v => do scalarVariable v (← localSlot v.name)
  let vars := params ++ locals
  let body ← w.blocks.mapM fun (site,b) => do return (site,← convert vars b)
  return ⟨w.name,params,locals,w.entry,body,w.helpers⟩

private theorem retained {source : Scalar.Worker} (h : fromScalar source = some w) : w.helpers = source.helpers := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,body⟩ := Option.bind_eq_some.mp next
  obtain ⟨_,_,final⟩ := Option.bind_eq_some.mp body
  cases Option.some.inj final
  rfl

private def read (text : String) (types : Products) :=
  match Scalar.Parser.parseWorkerIn (declarations types) block text with
  | some w => some w
  | none => (Scalar.Parser.parseWorker text).bind fromScalar

private def valid (w : Function) :=
  let vs := w.vars
  decide (vs.map Variable.slot).Nodup &&
    decide ((w.name :: vs.map Variable.name ++ ["memcmp","vv_slice","vv_bytes"]).Nodup) &&
    w.blocks.all (·.2.compatible vs)

private def included (types : Products) (v : Variable) :=
  match v.ty with
  | .product n k => decide ((n,k) ∈ types.entries)
  | _ => true

def parse (text : String) (types : Products := {}) :=
  (read text types).filter (fun w =>
    valid w && (w.vars.all (included types) && decide (Scalar.WordHelper.Linked types.declarations w.helpers)))

theorem references (parsed : parse input_ types = some w) :
    ∃ ts, Scalar.Lexer.functionTokens input_ = some ts ∧ w.helpers = Scalar.WordHelper.references ts := by
  have raw := (Option.filter_eq_some.mp parsed).1
  unfold read at raw
  split at raw
  · rename_i v found
    cases Option.some.inj raw
    exact Scalar.Parser.helper_referencesIn found
  · obtain ⟨v,found,converted⟩ := Option.bind_eq_some.mp raw
    obtain ⟨ts,used,refs⟩ := Scalar.Parser.helper_references found
    exact ⟨ts,used,(retained converted).trans refs⟩

private theorem checks (parsed : parse raw types = some w) :
    w.vars.all (included types) ∧ Scalar.WordHelper.Linked types.declarations w.helpers := by
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp (Option.filter_eq_some.mp parsed).2).2

theorem declaration_used (parsed : parse input_ (products ds) = some w)
    (used : v ∈ w.vars) (ty : v.ty = .product name k) :
    ∃ raw ∈ ds, ∃ entries, typedefs raw = some entries ∧ (name,k) ∈ entries := by
  have ok := List.all_eq_true.mp (checks parsed).1 v used
  exact declared (by simpa [included,ty] using ok)

theorem helpers_linked (parsed : parse input_ (products ds) = some w) :
    Scalar.WordHelper.Linked ds w.helpers := (checks parsed).2

end Vive.C.Mapped.Body.Parser
