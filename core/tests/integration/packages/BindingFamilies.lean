-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises.Types

open Vive.Core Vive.Compiler.Package.Promises

-- A and B have independent spellings. Each expands to an eight-way
-- repeated tree; a different last argument must still distinguish them.
private def select (depth : Nat) (tip : Ty) : Option Families.Arguments :=
  let names := fun (arm : String) => (List.range (depth+1)).map fun i => s!"{arm}{i}"
  let edge := fun (arm : String) (leaf : Ty) =>
    ((names arm).tail.map fun n => Ty.named "Oct" (List.replicate 8 (.var n))) ++ [leaf]
  let params := names "A" ++ names "B"
  let receiver := Ty.named "Policy" (params.map Ty.var)
  let impl : InterfaceImpl := ⟨params,[receiver],"worker"⟩
  let actual := Ty.named "Policy" (edge "A" .word ++ edge "B" tip)
  Families.arguments? (MethodTable.direct []) "Policy" impl [receiver,actual] []

private def covers (args : Families.Arguments) (prior := "B0") : Bool :=
  let scope := bindingScope "worker" 1
  let spellings := Families.alternatives args.equations args.entry (.var "A0")
  let guards := scope :: spellings.map fun t => {scope with types := [t]}
  Need.bindingCovered ⟨"pick",[.var prior]⟩ [] ⟨"pick",scope.types⟩ guards

-- Matching the next open receiver establishes F=A0 without writing
-- the solved Oct tree into the second worker's contract.
private def forward (args : Families.Arguments) : Option Families.Arguments := do
  let child := Ty.var "#open2"
  let first ← args.refined[0]!
  let impl : InterfaceImpl := ⟨["X","L"],[.var "X",.var "X"],"detail"⟩
  Families.arguments? (MethodTable.direct []) "Box" impl [child,first,.var "F"] []
    [child,.var "A0",.var "F"] [child] args.images

def main : IO Unit := do
  let some both := select 10 .word | throw (IO.userError "equal chains did not resolve")
  let some split := select 10 .boolean | throw (IO.userError "distinct chains did not resolve")
  unless covers both && !covers split do throw (IO.userError "approval lost the final leaf")
  let some child := forward both | throw (IO.userError "nested family did not resolve")
  unless child.entry == [some (.var "A0"),none] && covers child "F" && !covers child "G" do
    throw (IO.userError "nested family lost its public operand or fixed an unrelated one")
  let shared := both.common split
  unless shared.refined[0]!.isSome && shared.refined[11]!.isNone do
    throw (IO.userError "worker merge changed the wrong operand")
