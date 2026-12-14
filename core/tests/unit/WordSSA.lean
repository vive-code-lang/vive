import Vive.Core.SSA.Build
import Vive.Core.SSA.Arguments
import Vive.Core.SSA.Retained
import Vive.Core.SSA.Coalescing
import Vive.Core.SSA.ArrayLength
import Vive.Core.SSA.Dependencies
import Vive.Core.SSA.Physical
import Vive.Core.SSA.Print

open Vive.Core

private def slot (name : String) (live := true) : Slot := {name, ty := .word, live}
private def step (pc : Nat) (op : Op) : Instr := .step op (pc+1) (pc+1)
private def source (mask i : Nat) := 4 + (mask >>> i) % 2

-- Compare all four joined values against their independent incoming sources.
-- The two original words are overwritten before the join on both paths.
private def joined (left right : Nat) : Bool := Id.run do
  let args := (List.range 7).map fun i => slot (toString i) (4 ≤ i)
  let decl : Proc := {(default : Proc) with args, yes := args.map (·.name)}
  let arm := fun start mask =>
    ((List.range 4).map fun i => step (start+i) (.set i (.reg (source mask i)))).toArray ++
    #[step (start+4) (.set 4 (.lit 37)),step (start+5) (.set 5 (.lit 42)),.jump 15]
  let code := #[Instr.jump 0] ++ arm 1 left ++ arm 8 right ++ #[.ret true]
  let g := SSA.build decl (code.set! 0 (.step (.cmp .eq (.reg 6) (.lit 0)) 1 8))
  return (List.range 4).all fun i => (List.range 4).all fun j =>
    (g.valueAt? 15 i == g.valueAt? 15 j) ==
      (source left i == source left j && source right i == source right j)

#guard (List.range 16).all fun left => (List.range 16).all (joined left)

private abbrev Env := Std.HashMap SSA.Value UInt64

private def value (env : Env) : SSA.Value → UInt64
  | .literal n => n
  | v => env.get! v

-- Execute the word operands by SSA name. No source or allocated frame is
-- available to this interpreter. The loop swaps its two parameters on every
-- backedge, which exercises simultaneous assignment and dynamic definitions.
private def swapLoop (n : UInt64) : List UInt64 := Id.run do
  let decl : Proc := {(default : Proc) with
    args := [slot "x",slot "y",slot "n"]
    locals := [slot "tmp" false]
    yes := ["x","y","n"]}
  let code : Array Instr := #[.step (.cmp .eq (.reg 2) (.lit 0)) 6 1,
    step 1 (.set 3 (.reg 0)),step 2 (.set 0 (.reg 1)),step 3 (.set 1 (.reg 3)),
    step 4 (.bin .sub 2 (.reg 2) (.lit 1)),.jump 0,.ret true]
  let g := SSA.build decl code
  let enter := fun (edge : SSA.Edge) (env : Env) =>
    (g.edgeArguments edge).foldl (init := env) fun out (dst,src) => out.insert dst (value env src)
  let mut env := enter .entry (({} : Env).insert (.input 0) 11 |>.insert (.input 1) 22 |>.insert (.input 2) n)
  let mut pc := 0
  for _ in [:6*n.toNat+2] do
    let site := g.sites[pc]!
    let read := fun (w : SSA.Word) => match w with
      | .literal k => k | .use v => value env v | .load _ => unreachable!
    let (next,ok) ← match site.instruction with
      | .step (.cmp f a b) y e => pure (if f.eval (read a) (read b) then (y,true) else (e,false))
      | .step (.bin f (.value _ _ (some d) _) a b) y _ => do
        env := env.insert d (f.eval (read a) (read b)); pure (y,true)
      | .step (.set ..) y _ | .jump y => pure (y,true)
      | .ret _ => return site.returns.map fun u => value env u.value
      | _ => unreachable!
    env := enter (.from pc (if ok then .success else .refusal)) env
    pc := next
  return []

#guard (List.range 12).all fun n =>
  swapLoop n.toUInt64 == (if n % 2 == 0 then [11,22,0] else [22,11,0])

-- The backedge copies x through a temporary. Its provisional name has
-- already escaped to that temporary when the loop resolves to the input.
#guard Id.run do
  let d : Proc := {(default : Proc) with
    args := [slot "x",slot "n"]
    locals := [slot "tmp" false], yes := ["x","n"]}
  let code : Array Instr := #[.step (.cmp .eq (.reg 1) (.lit 0)) 5 1,
    step 1 (.set 2 (.reg 0)),step 2 (.set 0 (.reg 2)),
    step 3 (.bin .sub 1 (.reg 1) (.lit 1)),.jump 0,.ret true]
  let g := SSA.build d code
  return g.valueAt? 2 2 == some (.input 0) && g.valueAt? 5 0 == some (.input 0)

-- A window check and the callee can both refuse into the same continuation.
-- Give the two returns different words and check that the preflight still
-- carries the caller's original word through the shared block.
private def callWindow : Bool := Id.run do
  let args : List Slot := [{name := "data", ty := .bytes, live := true},slot "cursor"]
  let d : Proc := {(default : Proc) with name := "reader", args, yes := ["data","cursor"], no := ["data","cursor"]}
  let code : Array Instr := #[.step (.call d.name [] [0,1] [⟨0,.lit 0,.lit 4,1⟩]) 1 1, .ret true]
  let g := SSA.build d code (SSA.signatures [d])
  let some cursor := g.sites[1]!.returns.find? (·.home == 1) | return false
  let returned := cursor.value
  let input := SSA.Value.input 1
  let retained := g.retainedValues fun _ => [1]
  if retained.resolve returned != input then return false
  let env : SSA.Environment := ({} : SSA.Environment).insert (.input 1) 17
    |>.insert (.result 0 1 true) 19 |>.insert (.result 0 1 false) 23
  return ([(SSA.Exit.success,19),(.refusal,23),(.preflight,17)] : List (SSA.Exit × UInt64)).all
    fun (exit,expected) => (g.enter (.from 0 exit) env).read returned == some expected

#guard callWindow

-- A later substitution makes two earlier columns coincide. Keep the first
-- parameter, then wake it again if the common input also collapses.
#guard Id.run do
  let p := SSA.Value.param 3
  let x := SSA.Value.input 0
  let column := fun (i : Nat) (a b : SSA.Value) =>
    SSA.Parameter.pack (p i) [.entry, .from 4 .success] 2 [(.entry,a), (.from 4 .success,b)]
  let rows := #[column 0 x (p 2), column 1 x (p 3), column 2 (p 3) (p 3)]
  let different := SSA.Substitution.simplify {} (rows.push (column 3 x (.input 1)))
  -- A retained call result and a parameter both reach the final input
  -- through earlier aliases. Both paths must end there in the table.
  let result := SSA.Value.result 4 0 true
  let seed := ({} : SSA.Substitution).insert result (p 1)
  let equal := SSA.Substitution.simplify seed (rows.push (column 3 x x))
  return different.resolve (p 1) == p 0 && equal[p 1]? == some x &&
    equal[result]? == some x && equal[p 2]? == some x

-- Resolving a stored result changes which value is common. Merge columns
-- with the same incoming values only when their exceptional edges agree.
#guard Id.run do
  let edges : List SSA.Edge := [.from 4 .success, .from 4 .refusal, .from 4 .preflight]
  let p := SSA.Value.param 5
  let column := fun i vs => SSA.Parameter.pack (p i) edges 3 (edges.zip vs)
  let x := SSA.Value.input 0
  let y := SSA.Value.input 1
  let result := SSA.Value.result 4 0 false
  let seed := ({} : SSA.Substitution).insert result x
  let rows := #[column 0 [x,result,y], column 1 [x,x,y], column 2 [x,y,x]]
  let aliases := SSA.Substitution.simplify seed rows
  return aliases.resolve (p 1) == p 0 && aliases.resolve (p 2) == p 2

-- A refused return keeps its full copy chain. The unobserved cycle
-- disappears, leaving both branches of the comparison at the return.
#guard Id.run do
  let args := ["out","mid","x","a","b"].map (slot ·)
  let decl : Proc := {(default : Proc) with args, no := ["out"]}
  let code := #[step 0 (.set 1 (.reg 2)),step 1 (.set 0 (.reg 1)),
    .step (.cmp .eq (.reg 2) (.lit 0)) 3 4,step 3 (.set 3 (.reg 4)),step 4 (.set 4 (.reg 3)),.ret false]
  let some body := SSA.coalesce decl code | return false
  return (body[0]! matches .step (.set 1 (.reg 2)) ..) &&
    (body[1]! matches .step (.set 0 (.reg 1)) ..) && (body[2]! matches .jump 5)

-- Each call rejoins at the next instruction. The intervening calls
-- leave the other slots alone even if this call took its refusal edge.
private def rejoinedCalls : Bool := Id.run do
  let callee : Proc := {(default : Proc) with name := "replace", args := [slot "x"], yes := ["x"], no := ["x"]}
  let names := ["a","b","c"]
  let d : Proc := {(default : Proc) with args := names.map (slot ·), yes := names}
  let code := (Array.range 3).map fun i => step i (.call callee.name [] [i] [])
  let g := SSA.build d (code ++ #[.jump 4,.ret true]) (SSA.signatures [callee])
  for returned in g.sites[4]!.returns do
    let i := returned.home
    let env : SSA.Environment := ({} : SSA.Environment).insert (.result i i true) 17 |>.insert (.result i i false) 23
    if (g.enter (.from i .success) env).read returned.value != some 17 ||
       (g.enter (.from i .refusal) env).read returned.value != some 23 then return false
  if g.sites[4]!.returns.length != 3 then return false
  -- Copy the first result before overwriting its slot between two joins.
  let calls := #[code[0]!,step 1 (.set 2 (.reg 0)),step 2 (.set 0 (.lit 29)),
    step 3 (.call callee.name [] [1] []),.ret true]
  let g := SSA.build d calls (SSA.signatures [callee])
  let some saved := g.valueAt? 4 2 | return false
  let env : SSA.Environment := ({} : SSA.Environment).insert (.result 0 0 true) 17 |>.insert (.result 0 0 false) 23
  return g.valueAt? 4 0 == some (.literal 29) &&
    (g.enter (.from 0 .success) env).read saved == some 17 &&
    (g.enter (.from 0 .refusal) env).read saved == some 23

#guard rejoinedCalls

-- The same pair of guards encloses a new definition of x and forwards y
-- unchanged. The XOR must see the intervening write.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "key",slot "x",slot "y"], yes := ["key"]}
  let gate := fun (pc : Nat) => (.step (.cmp .lt (.lit pc.toUInt64) (.reg 0)) (pc+1) 7 : Instr)
  let code := #[step 0 (.set 1 (.lit 3)),step 1 (.set 2 (.lit 5)),gate 2,step 3 (.set 1 (.lit 11)),
                gate 4,step 5 (.bin .xor 0 (.reg 1) (.reg 2)),.ret true,.ret false]
  let g := SSA.build d code
  return g.valueAt? 5 1 == some (.literal 11) && g.valueAt? 5 2 == some (.literal 5)

-- Refusal can enter from any call. The middle two edges see the
-- first call's success value. The later two and the final success see the intervening write.
private def refusedCalls : Bool := Id.run do
  let callee : Proc := {(default : Proc) with name := "replace", args := [slot "x"], yes := ["x"], no := ["x"]}
  let d : Proc := {(default : Proc) with args := [slot "a",slot "b"], yes := ["a","b"], no := ["a","b"]}
  let call := fun pc i => (.step (.call callee.name [] [i] []) (pc+1) 7 : Instr)
  let code := #[call 0 0,call 1 1,call 2 1,step 3 (.set 0 (.lit 29)),call 4 1,call 5 1,.ret true,.ret false]
  let g := SSA.build d code (SSA.signatures [callee])
  if g.valueAt? 6 0 != some (.literal 29) || g.valueAt? 6 1 != some (.result 5 1 true) then return false
  let some arg := g.sites[7]!.returns.find? (·.home == 0) | return false
  let env : SSA.Environment := ({} : SSA.Environment).insert (.result 0 0 true) 17 |>.insert (.result 0 0 false) 23
  return ([(0,23),(1,17),(2,17),(4,29),(5,29)] : List (Nat × UInt64)).all fun (i,x) =>
    (g.enter (.from i .refusal) env).read arg.value == some x

#guard refusedCalls

-- Two guards share a refusal tail. One branch changes y and a later
-- cleanup changes x. Every path inherits the same z.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x",slot "y",slot "z",slot "n"], no := ["x","y","z"]}
  let guardAt := fun (pc : Nat) dest => (.step (.cmp .lt (.lit pc.toUInt64) (.reg 3)) (pc+1) dest : Instr)
  let code := #[step 0 (.set 2 (.lit 37)), guardAt 1 7, guardAt 2 4, step 3 (.set 1 (.lit 23)),
    guardAt 4 7, guardAt 5 8, .ret true, .ret false, step 8 (.set 0 (.lit 29)), .jump 7]
  let g := SSA.build d code {}
  let env := ({} : SSA.Environment).insert (.input 0) 17 |>.insert (.input 1) 19
  let changed := g.enter (.from 3 .success) env
  let read := fun e values => g.sites[7]!.returns.map (fun arg => (g.enter e values).read arg.value)
  return read (.from 1 .refusal) env == [some 17,some 19,some 37] &&
    read (.from 4 .refusal) (g.enter (.from 2 .refusal) env) == [some 17,some 19,some 37] &&
    read (.from 4 .refusal) changed == [some 17,some 23,some 37] &&
    read (.from 9 .success) changed == [some 29,some 23,some 37]

-- An allocated frame has branch targets but no SSA block headers.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x"], yes := ["x"]}
  let g := SSA.physical #[.step (.cmp .eq (.reg 0) (.lit 0)) 1 2, .ret true, .ret false]
  let lines := (g.format d).splitOn "\n"
  return [1,2].all fun pc => lines.contains s!"^{pc}" && lines.contains (g.formatSites d [pc])

-- The two indices select identically sized arrays. Only the first row
-- supplied the checked length that reaches this edit.
private def carriesLength (key : Nat) : Bool :=
  let array := Ty.array 16 .word
  let store := Ty.slots (.cell array)
  let args := [{slot "rows" with ty := store}, slot "i", slot "j"]
  let locals := [{slot "table" false with ty := .ref store},
                 {slot "item" false with ty := .ref (.cell array)},
                 {slot "array" false with ty := .ref array}, slot "length" false]
  let d : Proc := {(default : Proc) with args, locals}
  let code := #[step 0 (.borrow 3 0 default),.step (.borrowCell 4 3 (.reg 1)) 2 6,
                .step (.borrowCell 5 4 (.lit 0)) 3 6,step 3 (.len 6 5),
                .step (.call "put" [] [0,key,6] []) 5 6,.ret true,.ret false]
  let put : Proc := {d with name := "put", locals := [], yes := ["rows"], no := ["rows"]}
  (SSA.build d code (SSA.signatures [put])).passesIndexedLength (fun i => d.slots[i]!.ty) 4 0 1

#guard carriesLength 1
#guard !carriesLength 2

-- Repeating an earlier guard must not displace the most recently
-- discovered neighbor from a bounded difference projection.
#guard Id.run do
  let args := (List.range 5).map fun i => slot (toString i)
  let code := #[1,2,3,4,1].mapIdx fun pc i => step pc (.cmp .lt (.reg 0) (.reg i))
  let g := SSA.build {(default : Proc) with args} (code.push (.ret true))
  let (words,complete) := (SSA.Dependencies.build g).slice {} [.value (.input 0)] {} 2
  return !complete && words.contains 0 && words.contains 4
