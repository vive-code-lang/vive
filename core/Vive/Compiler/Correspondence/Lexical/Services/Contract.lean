-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Effects

/-! A supplied implementation runs in a fresh lexical scope. Its input
    consists of the scalar packet and the explicitly named loans. A local
    value procedure keeps its own body and lexical name resolution. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Contract := String → List Loan → Option Scalar
abbrev Contracts := String → Contract

mutual

def Scalar.supply (find : Contract) : Scalar → Scalar
  | .invoke request args =>
    let args := supplyEach find args
    match request with
    | .procedure name loans =>
      match find name loans with
      | some body => .isolated (.tuple args) body
      | none => .invoke request args
    | _ => .invoke request args
  | .tuple args => .tuple (supplyEach find args)
  | .variant k w args => .variant k w (supplyEach find args)
  | .restrict r x => .restrict r (supply find x)
  | .binary t x y s => .binary t (supply find x) (supply find y) s
  | .compare op x y s => .compare op (supply find x) (supply find y) s
  | .choose c x y => .choose (supply find c) (supply find x) (supply find y)
  | .form op args => .form op (supplyEach find args)
  | .wordOp op x y => .wordOp op (supply find x) (supply find y)
  | .isolated args body => .isolated (supply find args) body
  | .recover k r x y => .recover k (supply find r) (supply find x) (supply find y)
  | .queued g n x y => .queued g n (supply find x) (supply find y)
  | .propagate c x => .propagate c (supply find x)
  | .project p x => .project p (supply find x)
  | .update p x y => .update p (supply find x) (supply find y)
  | .withVar n x y => .withVar n (supply find x) (supply find y)
  | x => x

def Scalar.supplyEach (find : Contract) : List Scalar → List Scalar
  | [] => []
  | x::xs => x.supply find :: supplyEach find xs

end

theorem Scalar.supply_call (bound : find n loans = some impl) :
    ((Scalar.invoke (.procedure n loans) args).supply find).value vars =
      (Scalar.operands vars (Scalar.supplyEach find args)).thenSome fun args =>
        impl.value [(.actuals,args)] := by
  simp only [Scalar.supply,bound,Scalar.value]

def Block.supply (find : Contract) : Block → Block
  | .labels first steps => .labels (first.supply find) (steps.map (Option.map (Scalar.supply find)))
  | .declare n d x b => .declare n d (x.supply find) (supply find b)
  | .assign n d x b => .assign n d (x.supply find) (supply find b)
  | .effect s x b => .effect s (x.supply find) (supply find b)
  | .inspect s x arms bs b => .inspect s (x.supply find) arms (fun i => supply find (bs i)) (supply find b)
  | .branch s x y n b => .branch s (x.supply find) (supply find y) (supply find n) (supply find b)
  | .loop s x b rest => .loop s (x.supply find) (supply find b) (supply find rest)
  | .count n d x b rest => .count n d (x.supply find) (supply find b) (supply find rest)
  | .ret s x => .ret s (x.map (Scalar.supply find))
  | b => b

namespace Borrowed

def Definition.supply (d : Definition) (p : Program) (c : Contract) : Definition :=
  let available := fun n loans => if ((d.resolve n).bind p.find).isSome then none else c n loans
  {d with decl.body.body := d.decl.body.body.supply available}

def Program.supply (p : Program) (sources : Contracts) : Program :=
  {p with find := fun n => (p.find n).map (fun d => d.supply p (sources n))}

theorem Program.supply_iff : Program.supply p sources key = some supplied ↔
    ∃ d, p key = some d ∧ d.supply p (sources key) = supplied :=
  Option.map_eq_some'

end Borrowed

end Vive.Compiler.Correspondence.Lexical
