-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Blocks
import Vive.C.Scalar.Ordered.Region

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

private def payload (vs : Vars) : Nat → Tokens → Option (Labels × Tokens)
  | _,[] => some ([],[])
  | _,ts@(.symbol "}" :: _) => some ([],ts)
  | n+1,ts => do
    let (item,ts) ← label vs ts
    let (items,ts) ← payload vs n ts
    return (item::items,ts)
  | 0,_ => none

private def gate (vs : Vars) (local_ : String) (g : Scalar.Ordered.Guard) : Option Gate := do
  let ⟨[],.inline hi lo,[.binary .ge laps min_,.binary .le bound (.binary .div size width)]⟩ := g | none
  guard (decide (hi = bound ∧ laps = .load (.outer (.name local_))))
  let .reg counter ← operand vs lo | none
  let .reg limit ← operand vs hi | none
  let .lit minimum ← operand vs min_ | none
  let .lit scale ← operand vs width | none
  return ⟨counter,limit,minimum,← extent vs size,scale⟩

private def preamble (ts : Tokens) : Option Tokens := do
  let .symbol "{" :: .name "uint64_t" :: .name "laps" :: .symbol ";" :: .name "if" :: .symbol "(" :: ts := ts | none
  return ts

private def fallback (vs : Vars) (ts : Tokens) : Option Branch := do
  let ((_,.branch test yes no),_) ← label vs ts | none
  return ⟨test,yes,no⟩

private def simple (vs : Vars) (entry : String) (ts : Tokens) : Option (Labels × Tokens) := do
  let ts ← preamble ts
  let (g,.symbol "{" :: ts) ← Scalar.Ordered.Guard.parse ts | none
  let (first,ts) ← Scalar.Parser.jump ts
  let (body,.symbol "}" :: .symbol "}" :: rest) ← payload vs ts.length ts | none
  let some (.branch test yes no) := body.lookup first | none
  let loop : Region := ⟨← gate vs "laps" g,none,← fallback vs rest,⟨test,yes,no⟩⟩
  let entries := body.map fun (key,b) => (key,if key == first then Block.ordered loop false else b)
  return ((entry,.ordered loop true)::entries,rest)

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
  let ((first,.jump start)::body,[]) ← payload (vs ++ ds) r.body.length r.body | none
  guard (first == r.first && first != r.next)
  let hot : Branch := ⟨.cmp .lt (.reg i) (.reg n),start,r.exit⟩
  let setup : Iteration := ⟨i,n,init,step⟩
  let loop : Region := ⟨← gate vs r.laps r.guard,some setup,← fallback vs rest,hot⟩
  return (ds,(entry,.ordered loop true)::(first,.jump start)::body ++ [(r.next,.ordered loop false)],rest)

private def portion (vs : Vars) (first : Nat) (ts : Tokens) : Option (Vars × Labels × Tokens) := do
  if let .name entry :: .symbol ":" :: body := ts then
    if (preamble body).isSome then
      guard (Scalar.Lexer.identifier entry && vs.all fun v => v.name != "laps" && v.name != "lap")
      if let some (code,rest) := simple vs entry body then return ([],code,rest)
      return ← counted vs first entry body
    let (one,ts) ← label vs ts
    return ([],[one],ts)
  -- A proved branch may leave its original body without a label. Parse
  -- the complete block and give it a name no C jump can target.
  let (unused,tail) ← block vs ts
  return ([],[(".unreachable." ++ toString ts.length,unused)],tail)

private def code (vs : Vars) : Nat → Nat → Tokens → Option (Vars × Labels)
  | _,_,[.symbol "}"] => some ([],[])
  | fuel+1,start,ts => do
    let (ds,body,ts) ← portion vs start ts
    let (more,rest) ← code vs fuel (start+ds.length) ts
    return (ds ++ more,body ++ rest)
  | 0,_,_ => none

def entries (vs : Vars) (ts : Tokens) : Option (Vars × Labels) :=
  code vs ts.length (vs.foldl (fun n v => max n (v.slot+1)) 0) ts

end Vive.C.Mapped.Body.Parser
