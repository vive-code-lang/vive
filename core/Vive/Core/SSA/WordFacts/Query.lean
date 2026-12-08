-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Memo

namespace Vive.Core.SSA.WordFacts

namespace Memo

abbrev Lookup (c : Context) (σ : Type) := (k : Value) → k ∈ keys c → StateM σ Known

def edgeFact (c : Context) (e : Edge) (v : Value) (r : Known) := match e with
  | .entry => r
  | .from pc _ => onEdge c.p e v (atSite c pc v r)

@[specialize] def merge (find : Lookup c σ) (list : List (Edge × Value))
    (sources : ∀ e v, (e,v) ∈ list → v ∈ keys c) (acc : Option Known) : StateM σ Known :=
  match list with
  | [] => pure (acc.getD {})
  | (e,v) :: rest => do
    let r := edgeFact c e v (← find v (sources _ _ (.head _)))
    merge find rest (fun e v h => sources e v (.tail _ h)) (some (acc.elim r (·.join r)))

@[inline] def operation (op : Operation Binding Word) (dst : Nat)
    (read : (w : Word) → (_ : w ∈ operands op := by repeat first | exact List.Mem.head _ | apply List.Mem.tail) → StateM σ Known) : StateM σ Known := do
  match op with
  | .set _ x => read x
  | .countZeros side _ x => return countKnown side (← read x)
  | .scalar _ (.wordOfOctet _) => return interval 0 255
  | .scalar _ (.integer f _ _) =>
    return if f.transfersToWord true then interval 0 f.src.upper.toNat.toUInt64 else {}
  | .divmod q _ x y =>
    let a ← read x
    let b ← read y
    return divKnown (dst == q.home) a b
  | .bin f _ x y => return binKnown f (← read x) (← read y)
  | .select f _ a b x y =>
    let left ← read a
    let right ← read b
    match compare? f left right with
    | some yes => if yes then read x else read y
    | none => return selectArms f a b x y left right (← read x) (← read y)
  | .byteLoad _ _ _ l | .octetLoad _ _ _ l => return interval 0 l.maxValue
  | _ => return {}

@[inline] def compute (find : Lookup c σ) (v : Value) : StateM σ Known :=
  match v with
  | .param .. =>
    match hit : c.params[v]? with
    | none => pure {}
    | some p => merge find p.incoming (fun _ _ row => input hit row) none
  | .result pc dst true =>
    match hit : c.p.graph.sites[pc]!.instruction with
    | .step op .. => operation op dst fun w mem => match w with
      | .literal n => pure (literal n)
      | .use k => find k (arg hit mem)
      | .load _ => pure {}
    | _ => pure {}
  | _ => pure {}

abbrev Answer (s : Cache) := {o : Known × Cache // Extends s o.2}

def query (c : Context) (v : Value) (s : Cache) : Answer s :=
  match v with
  | .literal n => ⟨(literal n,s),.self⟩
  | .input i => ⟨((c.formals[i]?.join.map literal).getD {},s),.self⟩
  | v =>
    match _hit : s[v]? with
    | some known => ⟨(known,s),.self⟩
    | none =>
      let seed := s.insert v {}
      let find : Lookup c (Store seed) := fun src _member held =>
        let answer := query c src held.val
        (answer.val.1,⟨answer.val.2,held.property.trans answer.property⟩)
      let out := compute find v ⟨seed,.self⟩
      ⟨(out.1,out.2.val.insert v out.1),((Extends.self.install _hit).trans out.2.property).install _hit⟩
termination_by rank c v s
decreasing_by exact decreases _member _hit held.property

end Memo

/-- A recursive definition in the cache initially has the full range.
Querying a cycle therefore returns a conservative answer. -/
@[inline] def known (c : Context) (v : Value) : StateM Cache Known := fun s =>
  (Memo.query c v s).val

end Vive.Core.SSA.WordFacts
