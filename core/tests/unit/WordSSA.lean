import Vive.Core.SSA.Build
import Vive.Core.SSA.Arguments
import Vive.Core.SSA.Retained
import Vive.Core.SSA.Coalescing
import Vive.Core.SSA.Dependencies
import Vive.Core.SSA.Physical
import Vive.Core.SSA.Print

open Vive.Core

private def slot (name : String) (live := true) : Slot := {name, ty := .word, live}
private def step (pc : Nat) (op : Op) : Instr := .step op (pc+1) (pc+1)
private def source (mask i : Nat) := 4 + (mask >>> i) % 2

-- Compare the four joined values with the two source masks.
-- The optional third arm swaps both sources of the first arm.
-- The first quotient survives a second division after the join.
private def joined (third : Bool) (left right : Nat) : Bool := Id.run do
  let args := (List.range 8).map fun i => slot (toString i) (4 ≤ i && i ≤ 6)
  let decl : Proc := {(default : Proc) with args, yes := args.map (·.name)}
  let join := if third then 25 else 18
  let fail := join + 2
  let arm := fun start mask =>
    ((List.range 4).map fun i => step (start+i) (.set i (.reg (source mask i)))).toArray ++
    #[step (start+4) (.set 4 (.lit 37)),step (start+5) (.set 5 (.lit 42)),.jump join]
  let code := #[.step (.cmp .lt (.reg 6) (.lit 100)) 1 fail, .step (.divmod 7 6 (.reg 4) (.reg 5)) 2 fail,
      .step (.cmp .lt (.reg 6) (.lit 50)) 3 (if third then 18 else fail),
      .step (.cmp .eq (.reg 6) (.lit 0)) 4 11] ++ arm 4 left ++ arm 11 right ++
    (if third then arm 18 (15-left) else #[]) ++
    #[.step (.divmod 4 5 (.reg 4) (.reg 5)) (join+1) fail, .ret true, .ret false]
  let g := SSA.build decl code
  if g.valueAt? (join+1) 7 != some (.result 1 7 true) then return false
  return (List.range 4).all fun i => (List.range 4).all fun j =>
    (g.valueAt? (join+1) i == g.valueAt? (join+1) j) ==
      (source left i == source left j && source right i == source right j)

#guard [false,true].all fun third =>
  (List.range 16).all fun left => (List.range 16).all (joined third left)

-- An early continue and a fallible nested branch return to the same
-- loop header. Both paths carry the quotient produced before the loop.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x",slot "y",slot "z",slot "n"], yes := ["z"]}
  let gate := fun (pc other : Nat) => (.step (.cmp .lt (.reg 2) (.reg 3)) (pc+1) other : Instr)
  let code := #[gate 0 14, .step (.divmod 0 1 (.reg 0) (.reg 3)) 2 14, step 2 (.set 2 (.lit 0)),
    gate 3 12, .step (.cmp .eq (.reg 2) (.lit 5)) 5 6, .jump 10,
    .step (.cmp .eq (.reg 3) (.lit 1)) 7 8, step 7 (.set 2 (.lit 3)),
    .step (.divmod 1 2 (.reg 2) (.reg 3)) 9 14, step 9 (.set 1 (.lit 1)),
    step 10 (.bin .add 2 (.reg 2) (.lit 1)), .jump 3, step 12 (.set 2 (.reg 0)), .ret true, .ret false]
  return (SSA.build d code).valueAt? 12 0 == some (.result 1 0 true)

-- Loop motion asks for the home of an invariant at the header even
-- when the first instruction that reads it is inside the body.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x",slot "sum",slot "n"], yes := ["sum"]}
  let code := #[step 0 (.bin .mul 0 (.reg 0) (.lit 3)), step 1 (.set 1 (.lit 0)),
    .step (.cmp .eq (.reg 2) (.lit 0)) 6 3,
    step 3 (.bin .add 1 (.reg 1) (.reg 0)), step 4 (.bin .sub 2 (.reg 2) (.lit 1)), .jump 2, .ret true]
  return (SSA.build d code).valueAt? 2 0 == some (.result 0 0 true)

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

-- Both exits enter the same jump cycle after the dead copy disappears.
#guard Id.run do
  let decl : Proc := {(default : Proc) with args := [slot "x",slot "unused"]}
  let code := #[.step (.cmp .eq (.reg 0) (.lit 0)) 1 2,step 1 (.set 1 (.reg 0)),.jump 1]
  let some body := SSA.coalesce decl code | return false
  return body[0]! matches .jump 1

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
  -- A deferred write can also live beyond the return and jump back.
  let detour := #[code[0]!, .step (.set 2 (.reg 0)) 4 4,step 2 (.call callee.name [] [1] []),
    .ret true,.step (.set 0 (.lit 29)) 2 2]
  let env : SSA.Environment := ({} : SSA.Environment).insert (.result 0 0 true) 17 |>.insert (.result 0 0 false) 23
  for (body,pc) in [(calls,4),(detour,3)] do
    let g := SSA.build d body (SSA.signatures [callee])
    let some saved := g.valueAt? pc 2 | return false
    if g.valueAt? pc 0 != some (.literal 29) ||
       (g.enter (.from 0 .success) env).read saved != some 17 ||
       (g.enter (.from 0 .refusal) env).read saved != some 23 then return false
  return true

#guard rejoinedCalls

-- Shared and separate refusals must both see the edits made before
-- each test. Only the separate second refusal overwrites y.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "key",slot "x",slot "y"], yes := ["key"], no := ["x","y"]}
  let gate := fun k yes no => (.step (.cmp .lt (.lit k) (.reg 0)) yes no : Instr)
  let init := #[step 0 (.set 1 (.lit 3)),step 1 (.set 2 (.lit 5))]
  let xor := fun i => step i (.bin .xor 0 (.reg 1) (.reg 2))
  let shared := init ++ #[gate 2 3 7,step 3 (.set 1 (.lit 11)),gate 4 5 7,xor 5,.ret true,.ret false]
  let separate := init ++ #[gate 2 4 3,.ret false,step 4 (.set 1 (.lit 11)),gate 4 8 6,
    step 6 (.set 2 (.lit 19)),.ret false,xor 8,.ret true]
  -- A successful test can do cleanup out of line before rejoining.
  let deferred := init ++ #[gate 2 8 7,step 3 (.set 2 (.lit 5)),gate 4 9 7,xor 5,.ret true,.ret false,
    .step (.set 1 (.lit 11)) 3 3,.jump 5]
  -- The divisor changes at a join. An early return divides again,
  -- while its sibling still needs the preceding quotient and remainder.
  let divide := fun ok => (.step (.divmod 1 2 (.reg 1) (.reg 0)) ok 12 : Instr)
  let early := SSA.build d #[divide 1,divide 2,gate 2 3 5,step 3 (.set 0 (.lit 4)),.jump 6,.jump 6,
    gate 3 10 7,divide 8,step 8 (.bin .xor 0 (.reg 0) (.reg 1)),.ret false,xor 10,.ret true,.ret false]
  let some divisor := early.valueAt? 6 0 | return false
  let env := ({} : SSA.Environment).insert (.input 0) 9
  if early.valueAt? 8 0 != some divisor || (early.enter (.from 5 .success) env).read divisor != some 9 ||
     (early.enter (.from 4 .success) env).read divisor != some 4 then return false
  for i in [1,2] do
    if early.valueAt? 9 i != some (.result 7 i true) || early.valueAt? 10 i != some (.result 1 i true) then
      return false
  let check := fun (body : Array Instr) (ok first second : Nat) (y : UInt64) =>
    let g := SSA.build d body
    let refused := fun (branch last : Nat) =>
      let env := g.enter (.from branch .refusal) {}
      g.sites[last]!.returns.map (fun arg => SSA.Environment.read env arg.value)
    g.valueAt? ok 1 == some (.literal 11) && g.valueAt? ok 2 == some (.literal 5) &&
      refused 2 first == [some 3,some 5] && refused second 7 == [some 11,some y]
  return check shared 5 7 4 5 && check separate 8 3 5 19 && check deferred 5 7 4 5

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

-- Two later paths jump to the same return, one via a nested cleanup.
-- The branch, loop and cleanup writes differ. All paths preserve z.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x",slot "y",slot "z",slot "n"], no := ["x","y","z"]}
  let guardAt := fun (pc : Nat) dest => (.step (.cmp .lt (.lit pc.toUInt64) (.reg 3)) (pc+1) dest : Instr)
  let code := #[step 0 (.set 2 (.lit 37)), guardAt 1 13, guardAt 2 4, step 3 (.set 1 (.lit 23)),
    guardAt 4 13, guardAt 5 9, step 6 (.set 1 (.lit 31)), step 7 (.set 3 (.lit 0)), .jump 5,
    guardAt 9 14, guardAt 10 18, guardAt 11 16, .ret true, .ret false,
    step 14 (.set 0 (.lit 29)), .jump 13, step 16 (.set 1 (.lit 41)), .jump 13,
    step 18 (.set 1 (.lit 43)), .jump 14]
  let g := SSA.build d code {}
  let env := ({} : SSA.Environment).insert (.input 0) 17 |>.insert (.input 1) 19
  let changed := g.enter (.from 3 .success) env
  let header := g.enter (.from 4 .success) changed
  let read := fun e values => g.sites[13]!.returns.map (fun arg => (g.enter e values).read arg.value)
  let left := fun e v => read (.from 15 .success) (g.enter e v)
  return read (.from 1 .refusal) env == [some 17,some 19,some 37] &&
    read (.from 4 .refusal) (g.enter (.from 2 .refusal) env) == [some 17,some 19,some 37] &&
    read (.from 4 .refusal) changed == [some 17,some 23,some 37] &&
    left (.from 9 .refusal) header == [some 29,some 23,some 37] &&
    left (.from 9 .refusal) (g.enter (.from 8 .success) header) == [some 29,some 31,some 37] &&
    left (.from 19 .success) header == [some 29,some 43,some 37] &&
    read (.from 17 .success) header == [some 17,some 41,some 37]

-- The second refusal follows a long run of writes to y. The first
-- success may overwrite x and return early. In the other run, x is
-- overwritten in a long failure block after both returns.
private def sharedCleanup (early : Bool) : Bool := Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x",slot "y",slot "n"], yes := ["x"], no := ["x","y"]}
  let gate := fun k yes no => (.step (.cmp .lt (.reg 2) (.lit k)) yes no : Instr)
  let writes := (Array.range 8192).map fun i => step (6+i) (.set 1 (.lit i.toUInt64))
  let last := 6 + writes.size
  let no := last+3
  let cleanup := if early then #[] else (Array.range 8192).map fun i =>
    step (no+1+i) (.set 0 (.lit (100+i.toUInt64)))
  let code := #[step 0 (.set 0 (.reg 1)),gate 12 2 no,gate 6 3 6,gate 3 4 (no+1),
    if early then step 4 (.set 0 (.lit 37)) else .jump 5,if early then .ret true else .jump 6] ++
    writes ++ #[gate 9 (last+1) (no+1),step (last+1) (.set 0 (.lit 41)),.ret true,.ret false] ++
    cleanup ++ #[.jump no]
  let g := SSA.build d code
  let env := ({} : SSA.Environment).insert (.input 1) 17
  let refused := fun pc => g.enter (.from (no+1+cleanup.size) .success) (g.enter (.from pc .refusal) env)
  let read := fun v => g.sites[no]!.returns.map (fun arg => SSA.Environment.read v arg.value)
  let x := if early then 17 else 8291
  return read (g.enter (.from 1 .refusal) env) == [some 17,some 17] &&
    read (refused 3) == [some x,some 17] && read (refused last) == [some x,some 8191]

#guard sharedCleanup true
#guard sharedCleanup false

-- With x = 18 the outer loop exits immediately. With x = 17 each
-- refusal enters another loop. The innermost write then reaches
-- the return through every backedge.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x",slot "y",slot "n"], yes := ["x"]}
  let count := 4096
  let mut code := #[step 0 (.set 0 (.reg 1)), .jump 2]
  for k in [:count] do
    let outer := 2*count+3-k
    code := code.push (.step (.cmp .lt (.lit 17) (.reg 0)) outer (k+3))
  code := code.push (step (count+2) (.set 0 (.reg 2)))
  for k in [:count] do code := code.push (.jump (count+1-k))
  let g := SSA.build d (code.push (.ret true))
  let enter := fun y => g.enter (.from 1 .success) (({} : SSA.Environment).insert (.input 1) y |>.insert (.input 2) 23)
  let read := fun env => g.sites[code.size]!.returns.map (fun arg => SSA.Environment.read env arg.value)
  let mut env := enter 17
  for k in [:count] do env := g.enter (.from (k+2) .refusal) env
  for k in [:count] do env := g.enter (.from (count+3+k) .success) env
  return read (enter 18) == [some 18] && read env == [some 23]

-- Read a late merge whose other input comes from all the earlier
-- merges. After one write to y, its original copy in x survives.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x",slot "y",slot "n"], yes := ["x","y"]}
  let count := 4096
  let mut code := #[step 0 (.set 0 (.reg 1))]
  for i in [:count] do
    let pc := code.size
    code := code.push (.step (.cmp .eq (.reg 2) (.lit i.toUInt64)) (pc+1) (pc+3))
      |>.push (step (pc+1) (.set 1 (.lit (i.toUInt64+100)))) |>.push (.jump (pc+4)) |>.push (.jump (pc+4))
  let g := SSA.build d (code.push (.ret true))
  let mut env := ({} : SSA.Environment).insert (.input 1) 17
  for i in [:count] do
    let jump := 1 + 4*i + (if i == 1 then 2 else 3)
    env := g.enter (.from jump .success) env
  return g.sites[code.size]!.returns.map (fun arg => SSA.Environment.read env arg.value) == [some 17,some 101]


-- An allocated frame has branch targets but no SSA block headers.
#guard Id.run do
  let d : Proc := {(default : Proc) with args := [slot "x"], yes := ["x"]}
  let g := SSA.physical #[.step (.cmp .eq (.reg 0) (.lit 0)) 1 2, .ret true, .ret false]
  let lines := (g.format d).splitOn "\n"
  return [1,2].all fun pc => lines.contains s!"^{pc}" && lines.contains (g.formatSites d [pc])

-- Repeating an earlier guard must not displace the most recently
-- discovered neighbor from a bounded difference projection.
#guard Id.run do
  let args := (List.range 5).map fun i => slot (toString i)
  let code := #[1,2,3,4,1].mapIdx fun pc i => step pc (.cmp .lt (.reg 0) (.reg i))
  let g := SSA.build {(default : Proc) with args} (code.push (.ret true))
  let (words,complete) := (SSA.Dependencies.build g).slice {} [.value (.input 0)] {} 2
  return !complete && words.contains 0 && words.contains 4
