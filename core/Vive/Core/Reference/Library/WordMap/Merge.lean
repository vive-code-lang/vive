-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Read
import Vive.Core.Reference.Library.Adapter.Projection
import Vive.Core.Reference.Library.Adapter.Snapshot

/-! Partition an occupied-key merge by a comparison of the proposal
    and the resident. Check each exit against ordinary write semantics. -/
namespace Vive.Core.Reference.Library.WordMap.Merge
open Adapter

/-- A caller can offer a copy of an input word. The map worker takes the
    copy on success while the caller keeps its original input. -/
structure Offers (K : Type) [KeyForm K] where
  key : Bool
  value : Bool
  word : key → ∀ k : K, Snapshot.Represents (some .word) (KeyForm.stored k)

def Offers.words (key value : Bool) : Offers UInt64 :=
  ⟨key,value,fun _ k=>Snapshot.Represents.word k⟩
def Offers.general {K : Type} [KeyForm K] (value := false) : Offers K := ⟨false,value,by intro h;contradiction⟩
def Offers.moves {K : Type} [KeyForm K] (o : Offers K) :=
  (if o.key then [] else [1]) ++ if o.value then [] else [2]

variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

structure Test where
  op : IR.Cmp
  proposalFirst : Bool
  yes : Bool

def operand (r : Write.Request K) (proposal : Bool) := if proposal then r.value else r.old
def Test.eval (d : Test) (r : Write.Request K) := d.op.eval (operand r d.proposalFirst) (operand r !d.proposalFirst)
private def action (accept : Bool) : Write.Operation := if accept then .upsert else .tryInsert
private def layout (o : Offers K) (accept : Bool) := Write.layout (action accept) o.moves
private def apply (o : Offers K) (accept : Bool) (r : Write.Request K) := (layout o accept).apply (Write.spec (action accept) r)
def spec (o : Offers K) (d : Test) (x : {r : Write.Request K // r.read=wordValue}) := apply o (d.eval x.val==d.yes) x.val

private def chooses (d : Test) (b : Bool) (r : Write.Request K) := r.read=wordValue ∧ d.eval r=b
private abbrev Row (d : Test) (b : Bool) (s : Write.Case) := {x : Write.Sample s K // chooses d b x.r}
private abbrev state (d : Test) (b : Bool) (s : Write.Case) (x : Row (K:=K) d b s) :=
  Write.env x.val

private def scalar (x : Row (K:=K) d b s) : Env Bool Empty where
  scalar := operand x.val.r
  object e := nomatch e
  policy := x.val.r.policy
  memory _ := x.val.r.mem
  units := x.val.r.units

private def held : Write.Frame := #[.object (.ref (.atom .resident)),.object (.atom .proposal)]
private def args : Structured Bool Empty := #[.object (.ref (.word (.ref false))),.word (.ref true)]

private theorem slots (x : Row (K:=K) d b s) :
    (state d b s x).slots held = (scalar x).structured.slots args := by
  change #[some (.reference (x.val.r.toRequest.resident)),some (x.val.r.proposal)] =
    #[some (.reference (.word x.val.r.old)),some (.word x.val.r.value)]
  simp only [Borrow.Request.resident,Write.Request.proposal,x.property.1];rfl

private def callback (d : Test) (b : Bool) (s : Write.Case) (p : Checked) :
    Reader (World.structured (scalar (K:=K) (d:=d) (b:=b) (s:=s))) p where
  primitive := structured? scalar
  compare f a c :=
    if h : f=d.op ∧ a=.ref d.proposalFirst ∧ c=.ref (!d.proposalFirst) then
      some ⟨b,fun x => by rw [h.1,h.2.1,h.2.2];exact x.property.2⟩
    else none

private def check (d : Test) (b : Bool) (s : Write.Case) (p : Checked) :
    Summarize (state (K:=K) d b s) p := fun q f m => do
  if h : f=held ∧ m=0 then
    let c ← (callback (K:=K) d b s p).check q args args (b==d.yes)
    return ⟨b==d.yes,held,0,c.cost,false,fun x => by
      dsimp only [entry]
      rw [h.1,h.2,slots]
      exact c.executes x,by intro h;contradiction⟩
  none

private def copies (o : Offers K) (d : Test) (b : Bool) (s : Write.Case) :
    Snapshot.Resident (some .word) (state (K:=K) d b s) where
  accepts v := (o.key && v==.query) || (o.value && v==.proposal)
  value x v h := by
    rcases Bool.or_eq_true_iff.mp h with key | val
    · obtain ⟨yes,eq⟩ := Bool.and_eq_true_iff.mp key
      cases eq_of_beq eq
      exact o.word yes x.val.r.query
    · cases eq_of_beq (Bool.and_eq_true_iff.mp val).2
      change Snapshot.Represents _ (x.val.r.proposal)
      simp only [Write.Request.proposal,x.property.1]
      exact Snapshot.Represents.word x.val.r.value

/-- Suggest a contract from the resident handler. Acceptance still
    requires checking the caller, its selected callback and both exits. -/
def handler? (p : Checked) : Option CheckedProc := do
  let writer ← p.procs.find? (·.decl.sourceName == "map_merge")
  writer.code.findSome? fun
    | .step (.call name _ [_,_] _) _ _ => p.findProc? name
    | _ => none

def retained (q : CheckedProc) (n : Nat) :=
  q.decl.args[n]?.any fun slot => q.decl.yes.contains slot.name

def hint? (q : CheckedProc) : Option Test := do
  let .step (.scalar _ (.project 0 _)) i _ ← q.code[0]? | none
  let .step (.cmp op (.reg a) (.reg _)) y _ ← q.code[i]? | none
  let .ret yes ← q.code[y]? | none
  return ⟨op,a==1,yes⟩

def Test.text (d : Test) :=
  let cmp := match d.op,d.yes with
    | .eq,true => "==" | .eq,false => "!="
    | .lt,true => "<" | .lt,false => ">="
    | .le,true => "<=" | .le,false => ">"
  if d.proposalFirst then "proposal "++cmp++" resident" else "resident "++cmp++" proposal"

variable [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr]

private def case? (o : Offers K) (d : Test) (b : Bool) (p : Checked) (q : CheckedProc) :
    Option (Implementation (fun x : Subtype (chooses (K:=K) d b) => apply o (b==d.yes) x.val) p q) :=
  let c := (Write.paths (K:=K) p (action (b==d.yes))).restrict (chooses d b)
  let r := fun (k : Write.Case) =>
    let prior := c.reader k
    let guard_ : Summarize (c.world k) p := check (K:=K) d b k p
    let snapshot : Snapshot.Resident _ (c.world k) := copies o d b k
    {prior with
      worker := fun proc f m => guard_ proc f m <|> prior.worker proc f m
      primitive := fun op f m => prior.primitive op f m <|> snapshot.effect? op f m}
  ({c with reader := r}).project? (layout o (b==d.yes)) q

def certify? (o : Offers K) (d : Test) (p : Checked) (q : CheckedProc) : Option (Implementation (spec o d) p q) := do
  let a ← case? o d true p q
  let b ← case? o d false p q
  return ⟨a.cost.join b.cost,fun x => by
    unfold spec
    cases h:d.eval x.val
    · exact (b.executes ⟨x.val,x.property,h⟩).extend (Cost.right ..)
    · exact (a.executes ⟨x.val,x.property,h⟩).extend (Cost.left ..)⟩

end Vive.Core.Reference.Library.WordMap.Merge
