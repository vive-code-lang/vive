-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Blocks
import Vive.C.Scalar.Ordered.Region
import Vive.C.Views.Preheader.Parser
import Vive.C.Mapped.Worker.Loop

/-! Read the guarded clones of record-access loops. The comparison at
the preheader is the one reached by its selected jump. In a counted
for loop, each backedge executes its updates and the loop comparison.
Automatic words occupy fresh slots in declaration order. -/
namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)

private abbrev Labels := List (String × Block)

private def label (vs : Vars) (ts : Tokens) : Option ((String × Block) × Tokens) := do
  let .name key :: .symbol ":" :: ts := ts | none
  guard (Scalar.Lexer.identifier key)
  let (b,ts) ← block vs ts
  return ((key,b),ts)

private def fit (vs : Vars) (counter : Nat) (minimum : UInt64) (hi : Scalar.Expr) (checks : List Scalar.Expr) :
    Option Gate := do
  let limit ← operand vs hi
  let .binary .le _ (.binary .div _ width) :: _ := checks | none
  let .lit scale ← operand vs width | none
  let views ← checks.mapM fun test => do
    let .binary .le bound (.binary .div size divisor) := test | none
    guard (decide (bound = hi ∧ divisor = width))
    extent vs size
  return ⟨counter,limit,minimum,views,.capacity scale⟩

private def gate (vs : Vars) (local_ : String) (g : Views.Preheader.Guard) : Option Gate := do
  let ⟨[],count,.scalar (.binary .ge laps min_) :: checks⟩ := g | none
  guard (decide (laps = .load (.outer (.name local_))))
  let .lit minimum ← operand vs min_ | none
  match count with
  | .inline hi lo =>
    let .reg counter ← operand vs lo | none
    let tests ← checks.mapM fun c => match c with | .scalar test => some test | _ => none
    fit vs counter minimum hi tests
  | .runtime lo hi p =>
    let .reg counter ← operand vs lo | none
    let limit ← operand vs hi
    if nz : p.step ≠ 0 then
      let w : Walk := ⟨p.down,p.step,nz,p.relation,p.post⟩
      guard (decide (p = w.params))
      let views ← checks.mapM fun c => do
        let .window s := c | none
        guard (decide (s = ⟨s.extent,1,lo,false,1,false,0,w.down,w.step⟩))
        extent vs s.extent
      return ⟨counter,limit,minimum,views,.stride w⟩
    none

private def fallback (vs : Vars) (ts : Tokens) : Option Branch := do
  let ((_,.branch test yes no),_) ← label vs ts | none
  return ⟨test,yes,no⟩

/-- In a pre-test loop the entry jumps to the comparison. In a
    post-test loop it executes the first block before reaching the test. -/
private def simple (vs : Vars) (entry : String) (ts : Tokens) (accept : Test → Option Gate) :
    Option (Labels × Tokens) := do
  let (first,ts) ← Scalar.Parser.jump ts
  let (body,.symbol "}" :: .symbol "}" :: rest) := Scalar.TokenReader.many (label vs) ts | none
  let hot ← body.lookup first
  let ((start,cold),_) ← label vs rest
  let chosen : Option (String × Region × Block) := do
    if let (.branch test yes no,.branch t y n) := (hot,cold) then
      if let some g := accept test then
        let pass := decide (g.compares true test)
        if !g.postCount && (pass || decide (g.compares false test)) then
          let r : Region := ⟨g,none,⟨t,y,n⟩,⟨test,yes,no⟩,pass⟩
          return (first,r,Block.ordered r true)
    let (key,fast,g,pass) ← body.findSome? fun (key,b) => do
      let .branch test yes no := b | none
      guard (yes == first || no == first)
      let g ← accept test
      let pass := yes == first
      guard (decide (g.compares pass test))
      return (key,Branch.mk test yes no,g,pass)
    let slow := if pass then {fast with yes := start} else {fast with no := start}
    let r : Region := ⟨g,none,slow,fast,pass⟩
    return (key,r,Block.guarded r cold hot)
  let (latch,loop,begin_) ← chosen
  let entries := body.map fun (key,b) => (key,if key == latch then Block.ordered loop false else b)
  return ((entry,begin_)::entries,rest)

/-- A capacity-only dispatch gets its cursor from the selected comparison.
    Its threshold is zero even when the cursor starts past the limit. -/
private def direct (vs : Vars) (entry : String) (ts : Tokens) : Option (Labels × Tokens) := do
  let .symbol "{" :: .name "if" :: .symbol "(" :: ts := ts | none
  let (parts,.symbol "{" :: body) ← Scalar.Ordered.Guard.parts ts | none
  let checks ← parts.mapM fun part => do
    let (test,[]) ← Scalar.Parser.expression {} part | none
    return test
  let .binary .le hi _ :: _ := checks | none
  let limit ← operand vs hi
  simple vs entry body fun test => do
    let .cmp _ a b := test | none
    let .reg counter := if a == limit then b else a | none
    fit vs counter 0 hi checks

private def automatic (vs : Vars) (first : Nat) (xs : List Scalar.Variable) : Option Vars :=
  xs.zipIdx.mapM fun (v,i) => do
    guard (v.ty == .u64 && !v.pointer && vs.all (·.name != v.name))
    return ⟨first+i,v.name,.word,false⟩

private def writes (vs : Vars) : List Scalar.Action → Option Updates
  | [] => some []
  | .assign (.outer p) e :: xs => do return ((← vs.id? p),e)::(← writes vs xs)
  | _ => none

private def counted (vs : Vars) (first : Nat) (entry : String) (ts : Tokens) : Option (Vars × Labels × Tokens) := do
  let (r,rest) ← Scalar.Ordered.Region.parse ts (stem := entry)
  let ds ← automatic vs first r.declarations
  let init ← writes ds (Scalar.Parser.assignments r.initial)
  let step ← writes ds r.advances
  let i ← ds.id? (.name r.lap)
  let n ← ds.id? (.name r.laps)
  let ((first,.jump start)::body,[]) := Scalar.TokenReader.many (label (vs ++ ds)) r.body | none
  guard (first == r.first && first != r.next)
  let hot : Branch := ⟨.cmp .lt (.reg i) (.reg n),start,r.exit⟩
  let setup : Iteration := ⟨i,n,init,step⟩
  let test : Views.Preheader.Guard := ⟨r.guard.before,r.guard.count,r.guard.after.map .scalar⟩
  let loop : Region := ⟨← gate vs r.laps test,some setup,← fallback vs rest,hot,true⟩
  return (ds,(entry,.ordered loop true)::(first,.jump start)::body ++ [(r.next,.ordered loop false)],rest)

/-- A bare call passing the address of a struct has no effect if
the same unit defines an empty helper for that exact type. -/
private def resolve (r : Thunk Resources.Registry) (vs : Vars) (ts : Tokens) (b : Block) : Block := Id.run do
  let .call ⟨fn,[⟨i,.address⟩],next,_,none⟩ := b | return b
  unless ts.head? == some (.name fn) do return b
  return if idle vs r.get (i,fn) then .jump next else b

private def portion (r : Thunk Resources.Registry) (vs : Vars) (first : Nat) (ts : Tokens) : Option (Vars × Labels × Tokens) := do
  if let .name entry :: .symbol ":" :: body := ts then
    guard (Scalar.Lexer.identifier entry)
    if let some head := Scalar.Ordered.preamble body then
      guard (vs.all fun v => v.name != "laps" && v.name != "lap")
      if let some (g,.symbol "{" :: tail) := Views.Preheader.Guard.expression head then
        if let some test := gate vs "laps" g then
          if let some (code,rest) := simple vs entry tail (fun _ => some test) then return ([],code,rest)
      return ← counted vs first entry body
    if let some (code,rest) := direct vs entry body then return ([],code,rest)
    let (one,ts) ← block vs body
    return ([],[(entry,resolve r vs body one)],ts)
  -- A proved branch may leave its original body without a label. Parse
  -- the complete block and give it a name no C jump can target.
  let (unused,tail) ← block vs ts
  return ([],[(".unreachable." ++ toString ts.length,unused)],tail)

private def code (r : Thunk Resources.Registry) (vs : Vars) : Nat → Nat → Tokens → Option (Vars × Labels)
  | _,_,[.symbol "}"] => some ([],[])
  | fuel+1,start,ts => do
    let (ds,body,ts) ← portion r vs start ts
    let (more,rest) ← code r vs fuel (start+ds.length) ts
    return (ds ++ more,body ++ rest)
  | 0,_,_ => none

def entries (r : Thunk Resources.Registry) (vs : Vars) (ts : Tokens) : Option (Vars × Labels) :=
  code r vs ts.length (vs.foldl (fun n v => max n (v.slot+1)) 0) ts

end Vive.C.Mapped.Body.Parser
