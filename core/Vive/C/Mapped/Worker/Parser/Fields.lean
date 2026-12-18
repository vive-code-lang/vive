-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Declarations
import Vive.C.Scalar.Worker.Parser
import Vive.Analysis.Reachable.Fold
import Vive.C.Scalar.Effects.Writes
import Vive.C.MemberNames
import Vive.C.Resources.Registry

namespace Vive.C.Mapped.Body.Parser.Fields
open Scalar (Tokens)

private structure Uses where
  whole : Bool := false
  parts : Bool := false
  edges : List String := []

private abbrev Marks := Std.HashMap String Uses

/-- Keep the same C identifier for the product or one fresh name for
    each declared field. Record which representation each label uses. -/
private def rename (root : String) (fields : Vars) (ts : Tokens) : Option (Tokens × Marks) := do
  guard (!ts.any fun t => fields.any (fun v => t == .name v.name))
  go ts "" {} {} []
where
  go : Tokens → String → Uses → Marks → Tokens → Option (Tokens × Marks)
    | [],pc,seen,marks,out => some (out.reverse,marks.insert pc seen)
    | .name key :: .symbol ":" :: rest,pc,seen,marks,out => do
      guard (key != pc && !marks.contains key)
      go rest key {} (marks.insert pc seen) (.symbol ":" :: .name key :: out)
    | .name head :: .symbol "." :: .name member :: rest,pc,seen,marks,out =>
      if head != root then go rest pc seen marks (.name member :: .symbol "." :: .name head :: out)
      else do
        guard (out.head? != some (.symbol ".") && out.head? != some (.symbol "->"))
        let idx ← memberIndex? member
        let v ← fields[idx]?
        go rest pc {seen with parts := true} marks (.name v.name :: out)
    | .name head :: tail,pc,seen,marks,out =>
      go tail pc {seen with whole := seen.whole || head == root} marks (.name head :: out)
    | t :: tail,pc,seen,marks,out => go tail pc seen marks (t :: out)

private def members (types : Products) (r : Thunk Resources.Registry) (start : Nat) (root : Variable) : Option Vars := do
  let .product _ (.fields names) := root.ty | none
  guard (!root.pointer && !names.isEmpty)
  names.zipIdx.mapM fun (name,j) => do
    let (ty,[]) ← typeName types [.name name] | none
    -- Public members name the original typedef. Worker locals, arguments
    -- and disposers use the alias issued in this translation unit.
    let ty := match ty with
      | .product n k => .product (((r.get.aliases.find? (·.2 == n)).map Prod.fst).getD n) k
      | other => other
    return ⟨start+j,"s" ++ toString (start+j),ty,false⟩

private abbrev Labels := List (String × Block)

private def exits : Block → Option (List String)
  | .jump t | .assign _ _ t | .inject _ _ _ _ t | .product _ t => some [t]
  | .branch _ y n | .get _ _ _ _ y n => some [y,n]
  | .extract _ _ _ t miss => some (t :: (miss.map Prod.snd).toList)
  | .call c => some (c.yes :: c.no :: c.fault?.toList)
  | .ret _ | .negative _ => some []
  | .fragment f => some (Scalar.Effects.edges (.transfer f))
  | .ordered .. | .guarded .. | .owner .. => none

/-- A jump before a whole use closes the partition. A jump after a
    whole use can open it. Check the choice on every reachable edge. -/
private def intervals (entry : String) (root : Variable) (fields : Vars) (marks : Marks) (body : Labels) : Option Labels := do
  guard (marks.size == body.length+1)
  let marks ← body.foldlM (init := marks) fun m (label,b) => do
    let uses ← m[label]?
    return m.insert label {uses with edges := ← exits b}
  let follows : Std.HashSet String := .ofList (marks.toList.flatMap fun (_,p) => if p.whole then p.edges else [])
  let table := Std.HashMap.ofList body
  let phase := fun (loc : String) (active : Bool) =>
    match table[loc]? with
    | some (.jump dst) =>
      if (marks[dst]?).any (·.whole) then false
      else active || follows.contains loc
    | _ => active
  let step := fun (point : String × Bool) => do
    let (loc,active) := point
    let some requirement := marks[loc]? | throw "unknown partition label"
    if (requirement.whole && active) || (requirement.parts && !active) then
      throw "conflicting product and field accesses"
    return requirement.edges.map (fun next => (next,phase loc active))
  let visited ← (Analysis.Reachable.extendFromRoots [(entry,false)] step {}).toOption
  let blocks ← body.mapM fun (loc,b) => do
    let .jump target := b | return (loc,b)
    let fromOpen := visited.contains (loc,true)
    let fromClosed := visited.contains (loc,false)
    if fromOpen && !phase loc true || fromClosed && phase loc false then
      guard (!(fromOpen && fromClosed))
      return (loc,.product ⟨fromOpen,root.slot,fields.map Variable.slot,0⟩ target)
    else return (loc,b)
  guard (blocks.any (fun (_,b) => b matches .product ..))
  return blocks

private abbrev Reader := Scalar.Parser.Entries Variable Block

private def split (read : Reader) (types : Products) (r : Thunk Resources.Registry) (entry : String)
    (vs : Vars) (ts : Tokens) (root : Variable) : Option (Vars × Labels) := do
  let first := vs.foldl (fun n v => max n (v.slot+1)) 0
  let fields ← members types r first root
  let (code,marks) ← rename root.name fields ts
  guard (marks.toList.any fun (_,p) => p.parts)
  let ([],body) ← read (vs ++ fields) code | none
  return (fields,← intervals entry root fields marks body)

private def edited : Block → Bool
  | .fragment f => f.body.any (· matches .assign (.outer (.field ..)) _)
  | _ => false

def read (types : Products) (r : Thunk Resources.Registry) (start : Option (Scalar.Parser.Beginning Variable Unit))
    (ordinary : Reader) : Reader := fun vs ts =>
  let result := ordinary vs ts
  if types.entries.isEmpty || result.any (fun (_,body) => !body.any (edited ∘ Prod.snd)) then result
  else (start.bind fun w => w.locals.findSome? (split ordinary types r w.entry vs ts)) <|> result

end Vive.C.Mapped.Body.Parser.Fields
