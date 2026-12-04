-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Group.Program
import Vive.C.Scalar.Motion.Layout

namespace Vive.C.Objects.Motion
open Scalar (Tokens Place Expr)
open Machine (Code)
open Scalar.Motion (sources)

/-- The additional automatic variables of a scoped, labeled region.
    The containing declarations still determine types and parameter
    modes for expressions and calls. -/
structure Region where
  worker : Scalar.Worker
  keys : List Place

private def scalarVar (v : Variable) : Scalar.Variable :=
  ⟨(Scalar.CType.parse? v.ty).getD .u64,v.name,v.pointer⟩

/-- Give the scalar statement reader the labeled tokens preserved by
    the object parser. Its lexical checks include the nested braces
    and the declaration order within the region. -/
def physical (w : Worker) : Option Region := do
  let stream := w.blocks.flatMap fun (l,ts) => [.name l,.symbol ":"] ++ ts
  let (decls,blocks) ← Scalar.Parser.physicalBody (w.vars.map scalarVar) (stream ++ [.symbol "}"])
  guard (decls.all fun v => v.ty == .u64 && !v.pointer)
  let names := w.vars.map Variable.name ++ decls.map Scalar.Variable.name
  guard (decide (names.Nodup ∧ (blocks.map Prod.fst).Nodup))
  let worker := ⟨w.name,w.params.map scalarVar,w.locals.map scalarVar ++ decls,w.entry,blocks,w.helpers⟩
  return ⟨worker,decls.map Scalar.Variable.place⟩

def region (w : Worker) : Option Region := do
  guard (w.blocks.any fun (l,_) => l.endsWith "_entry")
  let r ← physical w
  guard (!r.keys.isEmpty)
  return r

inductive Block where
  | plain (code : Group.Statement)
  | save (key : Place) (value : Expr) (next : String)
  | load (dst key : Place) (next : String)
  deriving Repr

private def valid (r : Region) (e : Expr) := (sources e).all (!r.keys.contains ·)

def decode (r : Region) : Scalar.Block → Option Block
  | .ret ok => some (.plain (.atom (.ret ok)))
  | .call site => do
    guard (site.args.all fun arg => !r.keys.contains arg.place)
    return .plain (.call (Group.direct site))
  | .transfer ⟨[],[],next⟩ => some (.plain (.atom (.jump next)))
  | .transfer ⟨[],[.branch test yes],no⟩ => do
    guard (valid r test)
    return .plain (.atom (.branch test yes no))
  | .transfer ⟨[],[.assign (.outer p) e],next⟩ => do
    if r.keys.contains p then
      guard (valid r e)
      return .save p e next
    if let .load (.outer q) := e then
      if r.keys.contains q then return .load p q next
    guard (valid r e)
    return .plain (.atom (.assign p e next))
  | _ => none

def Region.fetch (r : Region) (label : String) := (r.worker.fetch label).bind (decode r)

structure Body where
  code : Code
  inner : Option Region

def ofCode (c : Code) : Body := ⟨c,region c.worker⟩

def Body.fetch (b : Body) (label : String) : Option Block :=
  match b.inner with
  | none => (Group.lookup b.code label).map .plain
  | some r => r.fetch label

end Vive.C.Objects.Motion
