-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.WordForms

/-! Recognize word formulas, conditionals and local bindings in a
    lexical segment. Opaque calls contribute unconstrained values.
    Only an exact successful result advances a labelled backedge. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
mutual
def explore (env : Environment) : (e : Scalar) → Summary env e
  | .lit w => .lit w
  | .var n => .name n
  | .restrict d x => .restrict d (explore env x)
  | .wordOp op x y => applyWord op (explore env x) (explore env y)
  | .binary op x y false => checked op (explore env x) (explore env y)
  | .compare k x y false => compare k (explore env x) (explore env y)
  | .choose c y n => .choose (explore env c) (explore env y) (explore env n)
  | .withVar n v b => .declare n (explore env v) (fun p => explore (env.add n p) b)
  | .recover n t y z => .recover n (explore env t) (fun p => explore (env.add n p) y) (explore env z)
  | .form op xs => shaped op (group env xs)
  | .variant tag size xs => variant tag size (group env xs)
  | .tuple xs => .tuple (group env xs)
  | .project p v => .project p (explore env v)
  | .refuse => .refuse
  | _ => .unknown

def group (env : Environment) : (xs : List Scalar) → Outputs.Group env xs
  | [] => .empty
  | x::xs => .group (explore env x) (group env xs)
end

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
