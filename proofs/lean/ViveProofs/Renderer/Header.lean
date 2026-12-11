-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker
import ViveProofs.Renderer.Header.Bodies
import ViveProofs.Renderer.Header.Counters
import ViveProofs.Renderer.Product.Header

/-!
# Linking a worker to its parsed word helper definitions

Inspection selects and parses the four active selection functions in
the supplied runtime header. Linking their executable bodies computes
exactly the specified helper calls for all arguments and every compiler
constant-detection hint. Substitution applies to any modeled worker.
-/
namespace ViveProofs.Renderer.Header
open Vive.C.Scalar Vive.C.Scalar.Header Selection

private theorem choose_expected (ok : Either choose fn) (h : Helpers) (c yes no : Number) :
    fn.apply h [c,yes,no] = some (selectWord c yes no) := by
  rcases ok with rfl | rfl <;> exact choose_ok ..

private theorem extreme_expected (ok : Either (extrema hi) fn) (calls : Chooses h) (x y : Number) :
    fn.apply h [x,y] = some (extremeWord hi x y) := by
  rcases ok with rfl | rfl <;> exact extrema_ok calls ..

/-- The select called by an extrema helper resolves to the previously
    parsed select definition. Its contract follows from its own body. -/
theorem link_eq (ok : Accepted lib) (hints : Hints) : lib.link hints = Helpers.specified := by
  let empty := noneLinked hints
  let select := fun c y n => lib.choose.apply empty [c,y,n]
  let base := { empty with select }
  have calls : Chooses base := choose_expected ok.1 empty
  have chooseEq : select = Helpers.specified.select := by
    funext c y n
    exact calls c y n
  have extremeEq : (fun (hi : Bool) x y => (if hi then lib.max else lib.min).apply base [x,y]) =
      Helpers.specified.extreme := by
    funext hi a b
    cases hi with
    | true => exact extreme_expected ok.2.2.2 calls a b
    | false => exact extreme_expected ok.2.2.1 calls a b
  change Helpers.mk select _ _ (fun _ => false) = Helpers.specified
  rw [extremeEq,chooseEq]
  rfl

theorem read_select32 (test : readArg args = some (c,Token.symbol "," :: ys))
    (yes : readArg ys = some (y,Token.symbol "," :: ns))
    (no : readArg ns = some (n,Token.symbol ")" :: rest)) :
    Vive.C.Scalar.Parser.readCall readArg scope "vv_select32" args =
      some (.cast .u32 (.wordSelect c y n),rest) := by
  simp [Vive.C.Scalar.Parser.readCall,Vive.C.Scalar.TokenReader.argumentPair,Vive.C.Scalar.Parser.macroType?,test,yes,no]

/-- The reader models the narrow helper by selecting a word, then
    narrowing it. Like the actual call this evaluates both alternatives
    and returns a uint32_t. -/
theorem select32_eval (ok : Checked p header) (hints : Hints) (get : Lookup) (c y n : Expr) :
    let h := ok.library.link hints
    (Expr.cast .u32 (.wordSelect c y n)).eval get h =
      (do ok.library.choose32.apply h [← c.eval get h, ← y.eval get h, ← n.eval get h]) := by
  dsimp only
  rw [link_eq ok.accepted]
  cases hc : c.eval get <;> cases hy : y.eval get <;> cases hn : n.eval get <;>
    simp only [Expr.eval,hc,hy,hn,Option.bind_eq_bind,Option.some_bind,Option.none_bind]
  rcases ok.accepted.2.1 with h | h <;> rw [h,choose32_ok] <;> rfl

/-- Execute a C worker with the helper bodies selected from the header. -/
def linked (p : Profile) (header : String) (hints : Hints) (worker : String)
    (addr : Address) (fuel : Nat) (store : Store) : Status :=
  match readLibrary p header with
  | some lib => runWorker worker addr fuel store (lib.link hints)
  | none => .undefined

theorem linked_worker (ok : Checked p header) :
    linked p header hints worker addr fuel store = runWorker worker addr fuel store := by
  simp [linked,ok.parsed,link_eq ok.accepted]

/-- Use both sets of helper declarations inspected from the same supplied
    runtime header under its feature directives. -/
theorem runtime_link (choices : Checked p text) (counts : Vive.C.Scalar.Header.Counters.Checked bits text)
    (enough : 64 ≤ tests) (hints : Hints) :
    counts.library.link (choices.library.link hints) tests = Helpers.specified := by
  rw [link_eq choices.accepted, Counters.link_eq counts.accepted enough]

end ViveProofs.Renderer.Header
