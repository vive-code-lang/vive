-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Plan
import Vive.Compiler.Correspondence.Expression.Source
import Vive.Surface.Concurrency.Admission

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

open Surface.Concurrency (Worker Scope checkedStatements functionDecl origin window? sourceTarget)

def formal (c : Expression.Source) (ref_ : Surface.Token) : Result Nat := do
  let some i := (functionDecl c.fn).params.findIdx? (fun p => origin c.fn ref_ == some p.name.toSite.key)
    | throw s!"'{ref_.text}' does not refer to an incoming formal"
  return i

private def endpoint (c : Expression.Source) (extent ref_ : Surface.Token) : Result Term := do
  if origin c.fn ref_ == some extent.toSite.key then return .extent
  return .input (← formal c ref_)

private def capture (c : Expression.Source) (extent : Surface.Token) : Surface.Expr → Result (Option Term)
  | .window .. => .ok none
  | .name t => (endpoint c extent t).map some
  | .literal _ n =>
    if n < UInt64.size then .ok (some (.literal n.toUInt64)) else .error "expected a word literal"
  | .boolean _ b => .ok (some (.literal (if b then 1 else 0)))
  | _ => .error "expected a scalar task capture"

private def demand (c : Expression.Source) (root : Nat) (extent : Surface.Token) (worker : Worker) :
    Result Demand := do
  let some (base,lo,hi) := window? worker | throw "expected one editable window per worker"
  unless (← formal c base) == root do throw "worker selects a different byte root"
  let start ← match lo with | none => pure (Term.literal 0) | some t => endpoint c extent t
  let stop ← endpoint c extent hi
  let name ← sourceTarget c.fn worker.call
  let some layout := c.layouts[name]? | throw s!"missing worker signature '{name}'"
  let some target := c.resolve layout.name | throw s!"missing selected worker '{layout.name}'"
  let .call _ args := worker.call | throw "expected a direct call"
  let some pos := args.findIdx? (· matches .window ..) | throw "missing window argument"
  unless layout.inputs.size == args.size && layout.inputs.all (fun slots => slots.size == 1) do
    throw "expected one slot per worker input"
  return ⟨⟨target,pos⟩,⟨start,stop⟩,←args.toList.mapM (capture c extent),layout.outputs.toList⟩

/-- Comparisons for an unsigned declared domain, omitting the
    endpoints already guaranteed by the word representation. -/
def bounds (x : Term) (lo hi : Nat) : List Test :=
  (if lo = 0 then [] else [⟨.literal lo.toUInt64,x⟩]) ++
  (if hi+1 = UInt64.size then [] else [⟨x,.literal hi.toUInt64⟩])

theorem bounds_iff (loFit : lo < UInt64.size) (hiFit : hi < UInt64.size) :
    (∀ t ∈ bounds x lo hi, t.order v) ↔ lo ≤ x.nat v ∧ x.nat v ≤ hi := by
  have fit : (x.get v).toNat < UInt64.size := (x.get v).toNat_lt
  unfold bounds Term.nat
  split <;> split <;> simp [Test.order,Term.get,UInt64.toNat_ofNat_of_lt' loFit,UInt64.toNat_ofNat_of_lt' hiFit] <;> omega

def domain (c : Expression.Source) (x : Term) (ty : Surface.Ty) : Result (List Test) := do
  let some d := c.types.domain ty | throw s!"expected an unsigned domain, found '{ty.spelling}'"
  unless 0 ≤ d.lower && d.lower ≤ d.upper && d.upper.toNat < UInt64.size do throw "expected an unsigned word domain"
  return bounds x d.lower.toNat d.upper.toNat

/-- Read the direct lexical profile. One editable input and unsigned
    scalar parameters feed a named extent followed by a task scope.
    Bounds use lexical origins and targets use the checked call map.
    This calculation is independent of the generated instructions. -/
def request (c : Expression.Source) : Result Plan := do
  unless c.adapter?.isNone do throw "expected the authored scope parent"
  let some body := checkedStatements c.fn | throw "missing checked task statements"
  let [.bind extent _ value,.taskScope group statements] := body.toList
    | throw "expected a converted extent followed by its scope"
  let scope ← Surface.Concurrency.scope c.fn.path group statements
  let some part := Surface.Concurrency.partition? scope | throw "expected an editable task partition"
  let root ← formal c part.root
  let some (.field (.name token) field) := Surface.Concurrency.extentInput? value | throw "expected a named byte length"
  unless field.text == "len" && (← formal c token) == root do throw "extent does not measure the parent"
  let some ty := (c.fn.exprs[value.site.key]?).bind Surface.ExprInfo.conversion? | throw "missing extent conversion"
  let limit ← domain c .extent ty
  let some layout := c.layouts[c.fn.decl.name.text]? | throw "missing parent layout"
  let some target := c.resolve layout.name | throw "missing selected parent"
  let n := c.fn.params.size
  unless layout.inputs.size == n && layout.inputs.all (fun slots => slots.size == 1) &&
      n == (functionDecl c.fn).params.size do throw "expected one input slot per formal"
  let mut checks := []
  for i in [:n] do
    let ty := c.fn.params[i]!.2
    if i == root then
      unless ty == .view .mutableBytes do throw "expected an editable Bytes formal"
    else checks := checks ++ (← domain c (.input i) ty)
  let jobs ← scope.children.toList.mapM (demand c root extent)
  let fore ← scope.foreground.mapM (demand c root extent)
  return ⟨target,(layout.inputs.flatten ++ layout.outputs).toList,n,root,checks ++ limit,part.forward,jobs,fore⟩

end Vive.Compiler.Correspondence.Tasks.Prefix
