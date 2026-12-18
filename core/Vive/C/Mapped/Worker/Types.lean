-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Products

/-! C operand types for the worker interpreter. In particular both
operands of a word sum or comparison have type uint64_t, and an
indexed record pointer has the actual type of its parsed cast. -/
namespace Vive.C.Mapped.Body
open Vive.Core.IR (Arg)

def Vars.typeOf (vs : Vars) : Arg → Option CType
  | .lit _ => some .word
  | .reg i => vs.type? i

def Vars.word (vs : Vars) (a : Arg) := vs.typeOf a == some .word
def Vars.object (vs : Vars) (i : Nat) := vs.type? i matches some (.object _)

def Element.resultType : Element → CType
  | .record t => .object t
  | .text => .text

def Projection.matchesType (ty : CType) : Projection → Bool
  | .word _ => ty == .word
  | .flag _ => ty == .flag
  | .pointer _ | .address _ => (ty matches .object _)
  | .descriptor text _ | .span text .. => ty == (if text then .text else .sequence)

def Expr.compatible (vs : Vars) (registry : Thunk Resources.Registry) (ty : CType) : Expr → Bool
  | .wrap src depth ps => wrapMatches vs registry src depth ps ty
  | .member i path => memberMatches vs registry i path ty
  | .value a => vs.typeOf a == some ty
  | .tag i => ty == .word && (vs.type? i matches some (.product _ (.arms ..)))
  | .fromFlag i => ty == .word && vs.type? i == some .flag
  | .literal _ => ty == .flag
  | .different x y => ty == .flag && vs.type? x == some .flag && vs.type? y == some .flag
  | .mask32 i _ => ty == .word && vs.type? i == some .u32
  | .predicate _ => ty == .flag
  | .numeric _ => (ty matches .word | .fixed _)
  | .field src p => vs.object src && p.matchesType ty
  | .item src e i => vs.type? src == some .sequence && vs.word i && ty == e.resultType
  | .length src => ty == .word && (vs.type? src matches some .text | some .sequence | some .owner | some .vector)

def Test.compatible (vs : Vars) : Test → Bool
  | .cmp _ a b => vs.word a && vs.word b
  | .flagEq i j => vs.type? i == some .flag && vs.type? j == some .flag
  | .equal i j => vs.type? i == some .text && vs.type? j == some .text

def Region.compatible (vs : Vars) (r : Region) :=
  let g := r.gate
  vs.word (.reg g.counter) && vs.word (.reg g.limit) && g.views.all (fun v => vs.type? v == some .sequence) &&
    r.slow.test.compatible vs && r.fast.test.compatible vs

def ownerTypes (vs : Vars) : Owners.Operation → Bool
  | .vector (.exchange d idx (.slot i) ..) => vs.type? d == some .vector && vs.word idx && vs.word (.reg i)
  | .vector (.exchange d idx (.cell j) ..) => vs.type? d == some .vector && vs.word idx && vs.word j
  | .vector (.within d range ..) => vs.type? d == some .vector && vs.word range.first && vs.word range.stop && range.dest.all vs.word
  | .vector (.shrink d n ..) | .vector (.reserve d n ..) | .vector (.init d n ..) => vs.type? d == some .vector && vs.word n
  | .vector (.releaseEmpty b ..) => vs.type? b == some .vector
  | .vector (.put b d ..) | .vector (.take b d ..)
  | .vector (.capacity d b ..) => vs.type? b == some .vector && vs.word (.reg d)
  | .vector (.drop b target ..) => vs.type? b == some .vector && vs.all (·.name != target)
  | .allocate _ dst n .. => vs.type? dst == some .owner && vs.word n
  | .fromWords d xs .. => vs.type? d == some .owner && xs.all vs.word
  | .store b i x .. => vs.type? b == some .owner && vs.word i && vs.word x
  | .load d b i .. => vs.type? b == some .owner && vs.word i && vs.word (.reg d)
  | .drop b _ => vs.type? b == some .owner

/-- The negative path can take addresses of automatic product cells.
    Each referenced destructor must have the matching type and an
    empty body in this unit, so it reads and writes no fields. -/
def idle (vs : Vars) (r : Resources.Registry) (action : Nat × String) : Bool :=
  match vs.type? action.1,r.find? action.2 with
  | some (.product name _),some (f,_) => f.pointee == name && f.body.isEmpty
  | _,_ => false

def Block.compatible (vs : Vars) (registry : Thunk Resources.Registry) : Block → Bool
  | .negative calls => calls.all fun a => idle vs registry.get a
  | .owner op => ownerTypes vs op
  | .ordered r _ => r.compatible vs
  | .guarded r cold hot => r.compatible vs && cold.compatible vs registry && hot.compatible vs registry
  | .inject i _ first ids _ | .extract i first ids .. =>
    match vs.type? i with
    | some (.product _ (.arms _ fields)) => fieldsMatch vs registry fields first ids
    | _ => false
  | .product op _ => op.typed vs registry
  | .ret _ | .jump _ | .fragment _ => true
  | .assign d e _ => (vs.type? d).any (e.compatible vs registry)
  | .get d i ty x .. => (vs.type? d).any ((Expr.item i ty x).compatible vs registry)
  | .branch b .. => b.compatible vs
  | .call site => vs.all (·.name != site.symbol)

end Vive.C.Mapped.Body
