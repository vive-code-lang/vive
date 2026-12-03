-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Dispatch
import Vive.Compiler.Correspondence.Lexical.Carriage

/-! A finite deterministic passage through a worker transports an
    obligation on its last symbolic state to its first. This is used
    before and after the source request contained in an adapter. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (Local activation)
namespace Passage

def goes (q : CheckedProc) (a b : Node) :=
  ∀ {σ α : Type} {v slots p policy} {oracle : Provider.Oracle σ} {calls meaning world} {c : Computation α} {post},
    a.state.Valid v slots q.decl.slots.length →
    (∀ {store}, b.state.Valid v store q.decl.slots.length →
      Follows (activation p policy oracle calls) meaning c world (b.site.pack q store world) post 0) →
    Follows (activation p policy oracle calls) meaning c world (a.site.pack q slots world) post 0

theorem cons (m : Move q pc s) (reachable : m.children = [a]) (h : goes q a b) :
    goes q (.here pc s) b := by
  intro σ α v slots p policy oracle calls meaning world c post valid next
  obtain ⟨child,hit,store,t,step⟩ := m.valid valid
  have eq : child = a := by simpa [reachable] using hit
  subst child
  have ran := step p policy world.1
  apply Follows.advance (y := a.site.pack q store world)
  · exact fun h => h
  · exact Local.direct (.ordinary ran) a.site.zero
  · intro tr z r; exact Local.unique ran a.site.zero r
  · exact h t next

def seek (q : CheckedProc) (bounds : Terms) (until_ : Site → Bool) :
    Nat → (start : Node) → Result {x // goes q start x}
  | 0,_ => .error "adapter path requires a backedge"
  | n+1,start => do
    if until_ start.site then return ⟨start,fun h next => next h⟩
    match start with
    | ⟨.stop _,_⟩ => throw "adapter returned before its request"
    | ⟨.here pc,s⟩ =>
      let m ← Move.through q pc s bounds
      match reachable : m.children with
      | [x] =>
        let ⟨y,h⟩ ← seek q bounds until_ n x
        return ⟨y,cons m reachable h⟩
      | _ => throw "adapter has multiple reachable successors"

structure Exit where
  flag : Bool
  state : State

def Exit.node (out : Exit) : Node := ⟨.stop out.flag,out.state⟩

def finish (q : CheckedProc) (start : Node) : Result {out : Exit // goes q start out.node} := do
  let stop := fun x : Site => x matches .stop _
  let ⟨⟨.stop ok,state⟩,h⟩ ← seek q [] stop (q.code.size+1) start | throw "unfinished adapter"
  return ⟨⟨ok,state⟩,h⟩

def exits (q : CheckedProc) (next : Option Row → Node) : (modes : List (Option Row)) →
    Result {out : Option Row → Exit // ∀ r ∈ modes, goes q (next r) (out r).node}
  | [] => .ok ⟨fun r => ⟨false,(next r).state⟩,by simp⟩
  | r::rs => do
    let ⟨head,h⟩ ← finish q (next r)
    let ⟨more,g⟩ ← exits q next rs
    return ⟨fun m => if m = r then head else more m,by
      intro m hit
      dsimp only; split
      · rename_i e; subst m; exact h
      · rename_i e; exact g m ((List.mem_cons.mp hit).resolve_left e)⟩

end Passage

end Vive.Compiler.Correspondence.Lexical
