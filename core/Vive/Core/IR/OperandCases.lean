-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! The IR declares each slot's role next to its parameter. For example, in
    `load (write.dst owner : Slot) (index : Word)` the instruction assigns
    `dst`, reads `owner` and visits `index` as a word. A list has the same
    role for each element. A `conditional` parameter takes its role from a
    flag in the same instruction and has an explicit visitor. The declaration
    macro erases the role qualifiers and exports the constructors in the
    specialized namespace.

    The table is only needed when Lean builds the visitors. Keep it behind
    a thunk so initializing the executable does not construct the table.
    The emitted functions inspect the actual instruction directly. -/

namespace Vive.Operand
open Lean

abbrev Fields := List (Name × List Name)

set_option compiler.extract_closed false

private partial def fieldRole (role : Name) : Term → Name
  | `(Slot) => role
  | `(Word) => `word
  | `(($t:term)) => fieldRole role t
  | `($f:ident Slot Word) => f.getId
  | `($c:ident $t:term) =>
    let k := fieldRole role t
    if k == .anonymous then .anonymous
    else if [`List,`Option].contains c.getId then c.getId ++ k else c.getId
  | _ => .anonymous

/-- Record the role of each operand for the instruction visitors. A slot
    without a qualifier denotes a read. -/
scoped syntax "with_operand_fields " ident command : command
macro_rules
| `(with_operand_fields $alias:ident $d:command) => do
  let `($[$summary:docComment]? inductive $name:ident $params:bracketedBinder* where
      $[$[$doc:docComment]? | $ids:ident $[($xs:ident* : $ty)]*]*
      deriving $classes:ident,*) := d
    | Macro.throwErrorAt d "expected explicit field binders"
  let mut table : Fields := []
  let mut paramsByCtor := #[]
  for id in ids, args in xs, types in ty do
    let mut roles := []
    let mut groups := #[]
    for group in args, t in types do
      let mut names := #[]
      for param in group do
        let (role,binder) := match param.getId with
          | .str mode arg => (mode,mkIdentFrom param (Name.mkSimple arg))
          | _ => (.anonymous,param)
        names := names.push binder
        roles := fieldRole (if role == .anonymous then `read else role) t :: roles
      groups := groups.push names
    paramsByCtor := paramsByCtor.push groups
    table := (id.getId,roles.reverse) :: table
  let d ← `($[$summary:docComment]? inductive $name:ident $params:bracketedBinder* where
      $[$[$doc:docComment]? | $ids:ident $[($paramsByCtor:ident* : $ty)]*]*
      deriving $classes:ident,*)
  let fields := mkIdent (name.getId ++ `fieldRoles)
  let decl ← `($d:command
    set_option compiler.extract_closed false in
    @[noinline] def $fields (_ : Unit) : Fields := $(Lean.quote table.reverse))
  if alias.getId == name.getId then return decl
  `($decl:command
    namespace $alias
    export $name ($ids:ident*)
    end $alias)

/-- Build one arm per constructor in declaration order. Using the recursor
    directly keeps the shared field projections small in native code. -/
@[noinline, nospecialize] def onFields (fields : Unit → Fields) (op : Term)
    (body : Name → List (Name × Term) → MacroM Term) (custom : List (Name × Term) := [])
    (motive : Option Term := none) : MacroM Term := do
  let arms ← (fields ()).toArray.mapM fun (ctor,roles) => do
    if let some f := custom.lookup ctor then return f
    let vars ← roles.mapM fun _ => withFreshMacroScope `(operand)
    let expr ← body ctor (roles.zip vars)
    if vars.isEmpty then return expr
    let args := vars.toArray.map fun v => (⟨v.raw⟩ : Ident)
    `(fun $args:ident* => $expr)
  let result := motive.getD (← `(fun _ => _))
  `(($op).casesOn (motive := $result) $arms:term*)

/-- Project the flat slot operands of one constructor, in order.
    A word contributes a read only if it is held in a register. -/
@[noinline] def slotList (writes : Bool) (fields : List (Name × Term)) : MacroM Term := do
  let modes : List Name := if writes then [`write,`take,`update,`clear] else [`read,`address,`take,`update,`word]
  let mut out ← `([])
  for (field,x) in fields.reverse do
    let .str container key := field | continue
    if !modes.contains (Name.mkSimple key) then continue
    if container == `List then
      if let `([]) := out then out := x else out ← `($x ++ $out)
    else if field == `word then out ← `(match $x:term with | .reg i => i :: $out | .lit _ => $out)
    else out ← `($x :: $out)
  return out

def inputs (fields : Unit → Fields) (op : Term) := onFields fields op fun _ => slotList false
def writes (fields : Unit → Fields) (op : Term) := onFields fields op fun _ => slotList true

end Vive.Operand
