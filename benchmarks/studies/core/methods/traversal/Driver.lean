import Vive.Values.Instantiation

open Vive.Values

@[extern "vive_instance_walk_start"] opaque startWalk
    (roots : @& List ProcInstance) (edges : @& Array (List ProcInstance)) : IO Unit
@[extern "vive_instance_walk_stop"] opaque stopWalk (outcome : @& Result (List ProcInstance)) : IO Unit

private def key (i : Nat) : ProcInstance :=
  if i = 0 then ⟨"same",[.word]⟩ else if i = 1 then ⟨"same",[.named "word" []]⟩ else ⟨toString i,[]⟩

private def index (x : ProcInstance) : Nat :=
  if x.name == "same" then if x.types == [.word] then 0 else 1 else x.name.toNat!

private def resultString : Result (List ProcInstance) → String
  | .error s => "E" ++ s
  | .ok xs => "O" ++ String.intercalate "," (xs.map fun x => toString (index x))

private def calls (edges : Array (List ProcInstance)) (fault : Nat) (x : ProcInstance) : Result (List ProcInstance) :=
  let i := index x
  if i == fault then .error (toString i) else .ok edges[i]!

private def grid : IO Unit := do
  let ids := [0,1,2]
  let roots := (List.range 8).map (fun mask => ids.filter mask.testBit) ++ [[2,1,0],[1,0,1]]
  for mask in [:512] do
    let edges := ids.toArray.map fun i =>
      let xs := ids.filter fun j => mask.testBit (3*i+j)
      ((if i % 2 == 0 then xs.take 1 else []) ++ xs).map key
    for (r,j) in roots.zipIdx do
      for fault in [:4] do
        let outcome := ProcInstance.reachableFromRoots (r.map key) (calls edges fault)
        IO.println s!"{mask} {j} {fault} {resultString outcome}"

def main (args : List String) : IO UInt32 := do
  let [mode,sizeText] := args | return 2
  let some n := sizeText.toNat? | return 2
  if mode == "grid" then
    grid
    return 0
  let keys := (List.range n).toArray.map key
  let edges := (List.range n).toArray.map fun i =>
    let next := if i+1<n then [keys[i+1]!] else []
    if mode == "ring" && i+1==n then [keys[0]!] else
      if mode == "fan" && i+2<n then next++[keys[i+2]!,keys[i+1]!] else next
  let roots := if n==0 then [] else if mode=="fan" then [keys[0]!,keys[0]!] else [keys[0]!]
  let fault := if mode=="fault" then n/2 else n
  startWalk roots edges
  let outcome := ProcInstance.reachableFromRoots roots (calls edges fault)
  stopWalk outcome
  match outcome with
  | .ok nodes =>
    unless nodes == keys.toList do return 1
    IO.println s!"{mode} {n} ok {nodes.length}"
  | .error message =>
    unless mode=="fault" && message==toString fault do return 1
    IO.println s!"{mode} {n} error {message}"
  return 0
