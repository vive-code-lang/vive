-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Memo

namespace Vive.Core.SSA.WordFacts

namespace Memo

/-- A suspended read retains the rest of one calculation. Only demanded
    operands, including the selected arm of a decided comparison, reach the cache. -/
inductive Demand (eligible : Value → Prop) where
  | done (k : Known)
  | read (v : Value) (member : eligible v) (then_ : Known → Demand eligible)

abbrev Task (c : Context) := Demand (· ∈ keys c)

abbrev Build (c : Context) (α : Type) := (α → Task c) → Task c

@[inline] instance : Monad (Build c) where
  pure x next := next x
  bind use more next := use fun x => more x next

def edgeFact (c : Context) (e : Edge) (v : Value) (r : Known) := match e with
  | .entry => r
  | .from pc _ => onEdge c.p e v (atSite c pc v r)

def merge (c : Context) (list : List (Edge × Value))
    (sources : ∀ e v, (e,v) ∈ list → v ∈ keys c) (acc : Option Known) : Task c :=
  match list with
  | [] => .done (acc.getD {})
  | (e,v) :: rest => .read v (sources _ _ (.head _)) fun x =>
    let r := edgeFact c e v x
    merge c rest (fun e v h => sources e v (.tail _ h)) (some (acc.elim r (·.join r)))

@[noinline] private def arms (f : Cmp) (a b x y : Word) (left right yes no : Known) :=
  selectArms f a b x y left right yes no

@[inline] def operation (op : Operation Binding Word) (dst : Nat)
    (read : (w : Word) → (_ : w ∈ operands op := by repeat first | exact List.Mem.head _ | apply List.Mem.tail) → Build c Known) : Build c Known := do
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
  | .bin f _ x y => return inline binKnown f (← read x) (← read y)
  | .select f _ a b x y =>
    let left ← read a
    let right ← read b
    match compare? f left right with
    | some yes => if yes then read x else read y
    | none => return arms f a b x y left right (← read x) (← read y)
  | .byteLoad _ _ _ l | .octetLoad _ _ _ l => return interval 0 l.maxValue
  | _ => return {}

@[noinline] def transfer (c : @& Context) (pc dst : Nat) : Task c :=
  match hit : c.p.graph.sites[pc]!.instruction with
  | .step op .. => operation op dst (fun w mem => match w with
    | .literal n => pure (inline literal n)
    | .use k => Demand.read k (arg hit mem)
    | .load _ => pure {}) Demand.done
  | _ => .done {}

@[inline] def compute (c : @& Context) (v : @& Value) : Task c :=
  match v with
  | .param .. =>
    match hit : c.params[v]? with
    | none => .done {}
    | some p => merge c p.incoming (fun _ _ row => input hit row) none
  | .result pc dst true => transfer c pc dst
  | _ => .done {}

@[inline] def ready? (c : Context) (v : Value) (s : Cache) : Option Known :=
  match v with
  | .literal n => some (literal n)
  | .input i => some ((c.formals[i]?.join.map literal).getD {})
  | v => s[v]?

abbrev Answer (c : Context) (v : Value) (s : Cache) :=
  {out : Known × Cache // Extends s out.2 ∧ ready? c v out.2 = some out.1}

theorem pending (miss : ready? c v s = none) (t : Cache) : ready? c v t = t[v]? := by
  unfold ready? at *
  split at miss <;> first | contradiction | rfl

private inductive Next : Demand eligible → Demand eligible → Prop where
  | read (k) : Next (resume k) (.read src m resume)

private instance : WellFoundedRelation (Demand eligible) :=
  ⟨Next,⟨fun job => by
    induction job with
    | done => exact ⟨_,fun _ h => by cases h⟩
    | read _ _ _ ih => exact ⟨_,fun _ h => by cases h; exact ih _⟩⟩⟩

abbrev Fresh (s : Cache) := {v : Value // s[v]? = none}

inductive Frames (c : Context) (s : Cache) where
  | nil
  | push (owner : Fresh s) (next : Known → Task c) (rest : Frames c s)

/-- A miss consumes a missing key by caching its full range. Returning
    pops a frame. A hit advances to a child of the current demand. -/
def drive (c : Context) (v : Fresh s) (job : Task c) (stack : Frames c s) (cache : Store s) :
    Known × Store s :=
  match job with
  | .read src _member then_ =>
    match hit : ready? c src cache.val with
    | some k => drive c v (then_ k) stack cache
    | none =>
      have fresh := (pending hit cache.val).symm.trans hit
      have new_ := cache.property.absent fresh
      drive c ⟨src,new_⟩ (compute c src) (.push v then_ stack)
        ⟨cache.val.insert src {},cache.property.install new_⟩
  | .done k =>
    match stack with
    | .nil => (k,cache)
    | .push owner next tail =>
      let t : Store s := if k = {} then cache else ⟨cache.val.insert v.val k,cache.property.install v.property⟩
      drive c owner (next k) tail t
termination_by (rank c cache.val,sizeOf stack,job)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Next.read k))
  · exact Prod.Lex.left _ _ ((inserted c cache.val src {}).2 _member fresh)
  · refine Prod.Lex.right' (Prod.Lex Nat.lt Next) ?_ (Prod.Lex.left _ _ (by simp; omega))
    split
    · exact Nat.le_refl _
    · exact (inserted c cache.val v.val k).1

def query (c : Context) (v : Value) (s : Cache) : Answer c v s :=
  match hit : ready? c v s with
  | some k => ⟨(k,s),.self,hit⟩
  | none =>
    have fresh := (pending hit s).symm.trans hit
    let (k,t) := drive c ⟨v,fresh⟩ (compute c v) .nil ⟨s.insert v {},Extends.self.install fresh⟩
    ⟨(k,t.val.insert v k),t.property.install fresh,by simp [pending hit]⟩

end Memo

/-- A recursive definition in the cache initially has the full range.
Querying a cycle therefore returns a conservative answer. -/
@[inline] def known (c : Context) (v : Value) : StateM Cache Known := fun s =>
  (Memo.query c v s).val

end Vive.Core.SSA.WordFacts
