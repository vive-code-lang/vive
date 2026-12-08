-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Symbols
import Vive.Compiler.Correspondence.Equality

/-! Translation validation for a straight-line sequence of expressions.
Copies and jumps are silent. A failed checked operation leaves the result
vacant and prevents evaluating any subsequent expression. -/
namespace Vive.Compiler.Correspondence
open Core Reference

inductive Action where
  | divide (a b : Symbol)
  | binary (op : IR.Bin) (a b : Symbol)
  | test (cmp : IR.Cmp) (a b : Symbol)
  | load (view index : Symbol)
  | store (view index value : Symbol)
  | call (target : String) (args : List Symbol)
  deriving DecidableEq

def write (m : Memory) (view : ByteView) (index value : UInt64) : Bool × Memory :=
  if (index.toNat ≥ view.length || value > 255) || !view.external then (false,m)
  else
    let data := m.regions[view.region]!.set! (view.start+index.toNat) value.toUInt8
    (true,{m with regions := view.region.set m.regions data})

/-- Source-level values, byte regions, and calls, with no physical registers or PCs.
    Callees run on the memory left by the preceding expression. -/
inductive Performed (p : Checked) (policy : RunPolicy) (env : Env) (m : Memory) :
    Action → Bool → Slots → Memory → Prop
  | divide (x : Symbol.get env a = some (some (.word u))) (y : Symbol.get env b = some (some (.word v))) :
      Performed p policy env m (.divide a b) (v != 0) #[some (.word (u/v)),some (.word (u%v))] m
  | binary (x : Symbol.get env a = some (some (.word u))) (y : Symbol.get env b = some (some (.word v))) :
      Performed p policy env m (.binary op a b) true #[some (.word (op.eval u v))] m
  | test (x : Symbol.get env a = some (some (.word u))) (y : Symbol.get env b = some (some (.word v))) :
      Performed p policy env m (.test cmp a b) (cmp.eval u v) #[] m
  | load (r : Symbol.get env view = some (some (.byteView bytes)))
      (i : Symbol.get env index = some (some (.word off))) :
      Performed p policy env m (.load view index) (off.toNat < bytes.length)
        #[some (.word (m.regions[bytes.region]![bytes.start+off.toNat]!.toUInt64))] m
  | store (r : Symbol.get env view = some (some (.byteView bytes)))
      (i : Symbol.get env index = some (some (.word off)))
      (v : Symbol.get env value = some (some (.word val)))
      (effect : write m bytes off val = (ok,after)) :
      Performed p policy env m (.store view index value) ok #[] after
  | call (target : Machine.findProc p name = .ok q) (local_ : q.decl.nativeLeaf.isNone = true)
      (body : Run p policy q 0 (entrySlots q (args.map fun x => (Symbol.get env x).join).toArray)
        m ok outputs after) :
      Performed p policy env m (.call name args) ok outputs after

inductive Evaluation (p : Checked) (policy : RunPolicy) (result : Symbol) :
    List Action → Env → Memory → Bool → Option Value → Memory → Prop
  | done (value : Symbol.get env result = some v) : Evaluation p policy result [] env m true v m
  | refused (step : Performed p policy env m action false outputs after) :
      Evaluation p policy result (action::rest) env m false none after
  | next (step : Performed p policy env m action true outputs after)
      (next : Evaluation p policy result rest (env.push outputs) after ok v final) :
      Evaluation p policy result (action::rest) env m ok v final

structure Meaning where
  actions : List Action
  result : Symbol
  deriving DecidableEq

def Meaning.prepend (a : Action) (body : Meaning) : Meaning :=
  ⟨a :: body.actions,body.result⟩

abbrev Stops (code : Array Instr) (result pc : Nat) (s : Shape) :=
  code[pc]? = some (.ret false) ∧ s[result]! = .vacant

inductive Derivation (code : Array Instr) (result : Nat) : Nat → Nat → Shape → Meaning → Prop
  | done (atPC : code[pc]? = some (.ret true)) : Derivation code result pc t s ⟨[],s[result]!⟩
  | jump (atPC : code[pc]? = some (.jump j)) (tail : Derivation code result j t s body) :
      Derivation code result pc t s body
  | clear (atPC : code[pc]? = some (.step (.clear dst) yes no))
      (tail : Derivation code result yes t (s.set! dst .vacant) body) :
      Derivation code result pc t s body
  | set (atPC : code[pc]? = some (.step (.set dst a) yes no)) (reads : s.read a ≠ .vacant)
      (tail : Derivation code result yes t (s.set! dst (Shape.read s a)) body) :
      Derivation code result pc t s body
  | divide (atPC : code[pc]? = some (.step (.divmod q r a b) yes no))
      (reads : s.read a ≠ .vacant ∧ s.read b ≠ .vacant)
      (failed : Stops code result no s)
      (tail : Derivation code result yes (t+1) ((s.set! q (.value t 0)).set! r (.value t 1)) body) :
      Derivation code result pc t s (body.prepend (.divide (s.read a) (s.read b)))
  | binary (atPC : code[pc]? = some (.step (.bin op dst a b) yes no))
      (reads : s.read a ≠ .vacant ∧ s.read b ≠ .vacant)
      (tail : Derivation code result yes (t+1) (s.set! dst (.value t 0)) body) :
      Derivation code result pc t s (body.prepend (.binary op (s.read a) (s.read b)))
  | test (atPC : code[pc]? = some (.step (.cmp op a b) yes no))
      (reads : s.read a ≠ .vacant ∧ s.read b ≠ .vacant)
      (failed : Stops code result no s) (tail : Derivation code result yes (t+1) s body) :
      Derivation code result pc t s (body.prepend (.test op (s.read a) (s.read b)))
  | load (atPC : code[pc]? = some (.step (.byteLoad dst i a .u8) yes no))
      (failed : Stops code result no s)
      (tail : Derivation code result yes (t+1) (s.set! dst (.value t 0)) body) :
      Derivation code result pc t s (body.prepend (.load s[i]! (s.read a)))
  | store (atPC : code[pc]? = some (.step (.byteStore i a b .u8) yes no))
      (failed : Stops code result no s) (tail : Derivation code result yes (t+1) s body) :
      Derivation code result pc t s (body.prepend (.store s[i]! (s.read a) (s.read b)))
  | call (atPC : code[pc]? = some (.step (.call name [] args []) yes no))
      (failed : code[no]? = some (.ret false))
      (tail : Derivation code result yes (t+1) (s.restore args t) body) :
      Derivation code result pc t s (body.prepend (.call name (args.map fun i => s[i]!)))

private def refusal (code : Array Instr) (result pc : Nat) (s : Shape) :
    Result (PLift (Stops code result pc s)) :=
  if failed : Stops code result pc s then .ok ⟨failed⟩
  else .error s!"PC {pc}: refusal must return with the result vacant"

private def reads (s : Shape) (a b : Arg) : Result (PLift (s.read a ≠ .vacant ∧ s.read b ≠ .vacant)) :=
  if h : s.read a ≠ .vacant ∧ s.read b ≠ .vacant then .ok ⟨h⟩
  else .error "operand has no source value"

def derive (code : Array Instr) (result : Nat) :
    (fuel pc t : Nat) → (s : Shape) → Result {body // Derivation code result pc t s body}
  | 0,pc,_,_ => .error s!"PC {pc}: cyclic expression"
  | k+1,pc,t,s => do
    match h : code[pc]? with
    | some (.ret true) => return ⟨_,.done h⟩
    | some (.jump j) =>
      let b ← derive code result k j t s
      return ⟨_,.jump h b.property⟩
    | some (.step (.clear dst) yes _) =>
      let b ← derive code result k yes t (s.set! dst .vacant)
      return ⟨_,.clear h b.property⟩
    | some (.step (.set dst a) yes _) =>
      let available ← reads s a a
      let b ← derive code result k yes t (s.set! dst (s.read a))
      return ⟨_,.set h available.down.1 b.property⟩
    | some (.step (.divmod q r x y) yes no) =>
      let available ← reads s x y
      let stop ← refusal code result no s
      let b ← derive code result k yes (t+1) ((s.set! q (.value t 0)).set! r (.value t 1))
      return ⟨_,.divide h available.down stop.down b.property⟩
    | some (.step (.bin _ dst x y) yes _) =>
      let available ← reads s x y
      let b ← derive code result k yes (t+1) (s.set! dst (.value t 0))
      return ⟨_,.binary h available.down b.property⟩
    | some (.step (.cmp _ x y) yes no) =>
      let available ← reads s x y
      let stop ← refusal code result no s
      let b ← derive code result k yes (t+1) s
      return ⟨_,.test h available.down stop.down b.property⟩
    | some (.step (.byteLoad dst _ _ .u8) yes no) =>
      let stop ← refusal code result no s
      let b ← derive code result k yes (t+1) (s.set! dst (.value t 0))
      return ⟨_,.load h stop.down b.property⟩
    | some (.step (.byteStore _ _ _ .u8) yes no) =>
      let stop ← refusal code result no s
      let b ← derive code result k yes (t+1) s
      return ⟨_,.store h stop.down b.property⟩
    | some (.step (.call _ [] args []) yes no) =>
      let next := s.restore args t
      if stop : code[no]? = some (.ret false) then
        let b ← derive code result k yes (t+1) next
        return ⟨_,.call h stop b.property⟩
      else throw s!"PC {no}: call refusal must return"
    | _ => throw s!"PC {pc}: instruction outside the straight-line expression fragment"

end Vive.Compiler.Correspondence
