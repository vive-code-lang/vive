-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer.Encoding
import Vive.Core.Requirements.Structural
import Vive.Core.Reference.Library.Adapter.Lending
import Vive.Core.Reference.Library.Adapter.Restrict
import Vive.Core.Reference.Library.Adapter.Structure

/-! Typed copies keep the whole value through assignments. Releasing a
temporary copy of a nonowning value has no memory effects. -/
namespace Vive.Core.Reference.Library.Adapter.Snapshot

def supports (graph : Option Checked) (v : Ty) :=
  (v.useParams (graph.elim [] (·.records)) .duplicate).isSome

def domain (v : Ty) := if v==.boolean then some IntDomain.word else v.intDomain?

def input (v : Ty) :=
  if v==.word then "" else ". Integers use their declared representation. Other values own no resources"

def Represents : Option IntDomain → Value → Prop
  | none,v => ∀ m, release v m=m
  | some d,v => ∃ n : Int, (d.rep.lower ≤ n ∧ n ≤ d.rep.upper) ∧ v=integerValue d (intWord n)

theorem Represents.word (v : UInt64) : Represents (some .word) (.word v) := by
  refine ⟨IntDomain.word.rep.decode v,?_,congrArg Value.word (IntRep.encode_decode64 false v).symm⟩
  rw [IntDomain.decode_word]
  change 0 ≤ (v.toNat : Int) ∧ (v.toNat : Int) ≤ 2^64-1
  have := v.toNat_lt
  omega

theorem Represents.inert (h : Represents ty v) (m : Memory) : release v m=m := by
  cases ty with
  | none => exact h m
  | some d =>
    obtain ⟨n,_,rfl⟩ := h
    unfold integerValue
    split <;>simp only [release]

/-- Copies of plain fields stay plain at any record depth. -/
theorem Represents.record (fields : List Value) (h : ∀ v ∈ fields, Represents none v) :
    Represents none (.record fields) := by
  intro m
  rw [release]
  induction fields with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldr_cons,ih (fun x hx => h x (.tail _ hx))]
    exact h v (.head _) m

private theorem octet (n : Int) (h : IntDomain.octet.rep.lower ≤ n ∧ n ≤ IntDomain.octet.rep.upper) :
    (intWord n).toUInt8.toUInt64=intWord n := by
  change 0 ≤ n ∧ n ≤ 255 at h
  apply UInt64.toNat_inj.mp
  have modulus := intWord_mod n
  simp only [UInt8.toNat_toUInt64,UInt64.toNat_toUInt8]
  omega

def assign (d : IntDomain) (src : Nat) : ScalarInstr :=
  .integer ⟨.set,d.rep,d⟩ (.reg src) (.lit 0)

theorem read {d : IntDomain} (range : d.rep.lower ≤ n ∧ n ≤ d.rep.upper)
    (held : liveAt t i = .ok (integerValue d (intWord n))) :
    readInteger t (.reg i) = .ok (intWord n) := by
  rw [readInteger,held]
  by_cases eq : d == .octet
  · rw [integerValue,if_pos eq]
    have same : d=IntDomain.octet := eq_of_beq eq
    subst d
    change Except.ok (intWord n).toUInt8.toUInt64=_
    rw [octet n range]
  · simp only [integerValue,if_neg eq,bind,Except.bind,pure,Except.pure]

theorem Represents.assign (h : Represents (some d) v) (held : liveAt t i=.ok v) :
    runOp p t m (.scalar out (assign d i)) = .ok ⟨true,t.set! out (some v),m⟩ := by
  obtain ⟨n,range,rfl⟩ := h
  have arg := read range held
  have eval : (IntOp.mk .set d.rep d).eval (intWord n) 0=some (intWord n) := by
    change some (intWord (d.rep.decode (intWord (d.rep.decode (intWord n)))))=_
    rw [d.rep.decode_intWord n range,d.rep.decode_intWord n range]
  rw [runOp,Snapshot.assign,scalarResult,arg,show readInteger t (.lit 0)=.ok 0 from rfl]
  simp only [bind,Except.bind,pure,Except.pure,eval,Option.map]

variable {e : World I W (Payload W V)} {p : Checked}

structure Resident (ty : Option IntDomain) (e : World I W (Payload W V)) where
  accepts : V → Bool
  value : ∀ x v, accepts v → Represents ty ((e x).object (.atom v))

namespace Resident
variable (r : Resident ty e)

private def pick (s : Structured W V) (i : Nat) :
    Option {v : V // s.object? i=some (.atom v) ∧ r.accepts v} :=
  match s.object? i with
  | some (.atom a) => if yes : r.accepts a then some ⟨a,rfl,yes⟩ else none
  | _ => none

def effect? (op : Op) (s : Structured W V) (m : Nat) : Option (Adapter.Effect e op s m) :=
  match op with
  | .drop i => do
    let ⟨v,live,plain⟩ ← r.pick s i
    return ⟨true,s.set! i .vacant,m,fun x => by
      simp only [runOp,(e x).held live,Env.put,Env.value,bind,Except.bind,pure,Except.pure,
        (r.value x v plain).inert]⟩
  | .set dst (.reg i) => do
    if d : ty=some .word then
      let ⟨v,live,plain⟩ ← r.pick s i
      return ⟨true,s.set! dst (.object (.atom v)),m,fun x => by
        have rep := r.value x v plain
        rw [d] at rep
        obtain ⟨n,_,val⟩ := rep
        change (e x).object (.atom v)=.word (intWord n) at val
        simp only [runOp,readArg,(e x).held live,Env.put,Env.value,val,bind,Except.bind,pure,Except.pure]⟩
    none
  | .scalar dst (.integer ⟨.bits,src,d⟩ (.reg i) (.lit b))
  | .scalar dst (.integer ⟨.set,src,d⟩ (.reg i) (.lit b)) => do
    if h : ty=some d ∧ src=d.rep ∧ b=0 then
      let ⟨v,live,plain⟩ ← r.pick s i
      return ⟨true,s.set! dst (.object (.atom v)),m,fun x => by
        have rep := r.value x v plain
        rw [h.1] at rep
        dsimp only
        rw [h.2.1,h.2.2, Env.put]
        exact rep.assign (p:=(e x).policy) ((e x).held live)⟩
    none
  | _ => none

def reader (base : Reader e p) : Reader e p :=
  { base with primitive := fun op s m => r.effect? op s m <|> base.primitive op s m }
end Resident


def Encoding (ty : Option IntDomain) (read : α → Value) := ∀ k, Represents ty (read k)

def family (c : Family (spec : I → Call) K W (Payload W V) p)
    (values : ∀ s, Resident ty (c.world s)) : Family spec K W (Payload W V) p :=
  {c with reader := fun s => (values s).reader (c.reader s)}

/-- An integer resident may travel through numeric registers. The model
    leaves other transfers unrestricted, including transfers of owners. -/
@[nospecialize] def method [DecidableEq W] [DecidableEq V] (text : Raw.Meaning) (ty : Option IntDomain)
    (cfg : (p : Checked) → Family (spec : I → Call) S W (Payload W V) p)
    (read : I → A → Value) (field : V)
    (lookup : ∀ p s x, ∃ k, ((cfg p).world s x).object (.atom field)=read ((cfg p).request s x) k)
    (layout : Option Layout := none) : Raw.Contract :=
  match ty with
  | none => Raw.observe layout text spec cfg
  | some d =>
    let text := if d==.word then text else
      {text with input:=text.input++". Each resident integer uses its declared representation"}
    let ready (x : I) := Encoding (some d) (read x)
    let paths p :=
      let c := (cfg p).restrict ready
      let values (s) : Resident (some d) (c.world s) := ⟨(· == field),fun x v live => by
        cases eq_of_beq live
        obtain ⟨k,h⟩ := lookup p s x.val
        exact h.symm ▸ x.property k⟩
      family c values
    Raw.observe layout text _ paths
end Vive.Core.Reference.Library.Adapter.Snapshot
