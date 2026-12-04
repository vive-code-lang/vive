-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Threaded.Operation
import Vive.C.Resources.Declaration

/-! Read the entire recursive C function, including its start switch,
all loops, the original-base free and every numbered return dispatch. -/
namespace Vive.C.Resources.Threaded

open Scalar (Tokens)
open Scalar.Header (consume)

private def entries : Nat → Nat → Tokens → Option (Nat × Tokens)
  | _,i,.symbol "}" :: .name "return" :: .symbol ";" :: ts => some (i,ts)
  | n+1,i,ts => do
    let tail ← consume ("case " ++ toString i ++ ": goto " ++ label i "enter" ++ ";") ts
    entries n (i+1) tail
  | 0,_,_ => none

private def dispatch : Nat → Nat → Tokens → Option (List Nat × Tokens)
  | _,_,.symbol "}" :: .name "return" :: .symbol ";" :: ts => some ([],ts)
  | n+1,i,ts => do
    let .name addr :: .symbol ";" :: ts ← consume ("case " ++ toString i ++ ": phase = 0; goto") ts | none
    let pc ← resumeID addr
    let (rest,tail) ← dispatch n (i+1) ts
    return (pc :: rest,tail)
  | 0,_,_ => none

def block (m : Mode) (i : Nat) (ts : Tokens) : Option (Loop × Tokens) := do
  let ts ← consume (m.enter i ++ m.step i) ts
  let (parts,ts) := Destructors.actions (clause m) ts.length ts
  let ts ← consume (m.leave i) ts
  let (dest,tail) ← dispatch ts.length 0 ts
  return (⟨m,parts,dest⟩,tail)

private def boxed (i : Nat) (ts : Tokens) : Option (Loop × Tokens) := do
  let .name name :: tail ← consume (label i "enter" ++ ": base = ((") ts | none
  let m := Mode.cell name 1
  if let some (.number n :: _) := consume ("*)frame)->data; " ++ m.field "link[0]" ++ " = (uintptr_t)up | (") tail then
    return ← block (.cell name n) i ts
  block m i ts

private def loops : Nat → Nat → Tokens → Option (List Loop)
  | 0,_,[.symbol "}"] => some []
  | 0,_,_ => none
  | n+1,i,ts => do
    let (body,ts) ← block .sparse i ts <|> block .dense i ts <|> boxed i ts
    return body :: (← loops n (i+1) ts)

def parse (ts : Tokens) : Option Program := do
  let .name name :: ts ← consume "static void" ts | none
  let ts ← consume head ts
  let (size,ts) ← entries ts.length 0 ts
  return ⟨name,← loops size 0 ts⟩

def read (texts : List String) (name : String) : Option (Program × Location) :=
  ((locate texts).filterMap (fun (ts,at_) => (parse ts).map (·,at_))).find? (·.1.name == name)

theorem issued (hit : read texts name = some (w,k)) :
    ∃ ts, Location.get? texts k = some ts ∧ parse ts = some w := by
  obtain ⟨⟨part,at_⟩,source,match_⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨v,seen,same⟩ := Option.map_eq_some'.mp match_
  cases same
  exact ⟨part,located source,seen⟩

end Vive.C.Resources.Threaded
