-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Rules

/-!
# Checked paths between the reduction boundaries

A path follows actual instruction successors. It accepts intervening
jumps and verifies the operation at each ordinary step together
with its operand bindings and destination. The loop condition
and the numerical request delimit the paths; each is read at the
position returned by the preceding path.
-/

namespace Vive.Core.Reference.Ambient.Region

/-- The scale in an address calculation can occur on either side. -/
def product : Op → Op
  | .bin .mul d (.lit k) (.reg i) => .bin .mul d (.reg i) (.lit k)
  | op => op

def canRetain : Rule → Bool
  | .drop _ => true
  | _ => false

inductive Walk (d : Plan) (q : CheckedProc) : Nat → Facts → List Rule → Nat → Facts → Prop where
  | done (known : target ⊆ facts) : Walk d q pc facts [] pc target
  | keep (read : canRetain r) (tail : Walk d q pc facts rs finish target) : Walk d q pc facts (r::rs) finish target
  | jump (hit : q.code[pc]? = some (.jump next)) (tail : Walk d q next facts rs finish target) :
      Walk d q pc facts rs finish target
  | limit (source : r.scale? d = some (i,w)) (known : r.needs d ⊆ facts)
      (check : q.code[pc]? = some (.step (.cmp .le (.reg i) (.lit n)) yes no))
      (positive : 0 < w.toNat) (bound : (2^64 - 1) / w.toNat ≤ n.toNat)
      (tail : Walk d q yes facts (r::rs) finish target) : Walk d q pc facts (r::rs) finish target
  | scaled (source : r.scale? d = some (i,w)) (known : r.needs d ⊆ facts)
      (high : q.code[pc]? = some (.step (.bin .mulHi scratch (.reg i) (.lit w)) test no))
      (zero : q.code[test]? = some (.step (.cmp .eq (.reg scratch) (.lit 0)) yes bad))
      (place : scratch < q.decl.slots.length) (fresh : scratch ∉ facts.map Prod.fst)
      (tail : Walk d q yes facts (r::rs) finish target) : Walk d q pc facts (r::rs) finish target
  | alias {r : Rule} (pure_ : r.accesses = false) (always : ∀ pt : Point d, r.ready pt) (hit : q.code[pc]? = some (.step (r.op d) yes no))
      (known : r.needs d ⊆ facts) (place : (r.write d).1 < q.decl.slots.length)
      (tail : Walk d q yes (facts.put (r.write d)) rs finish target) : Walk d q pc facts rs finish target
  | step {r : Rule} (hit : q.code[pc]? = some (.step raw yes no)) (form : product raw = r.op d)
      (known : r.needs d ⊆ facts) (place : (r.write d).1 < q.decl.slots.length)
      (tail : Walk d q yes (facts.put (r.write d)) rs finish target) : Walk d q pc facts (r::rs) finish target

private def walk [DecidableEq Op] (d : Plan) (q : CheckedProc) (target : Facts) :
    Nat → (pc : Nat) → (facts : Facts) → (rules : List Rule) → Option {end_ // Walk d q pc facts rules end_ target}
  | 0,_,_,_ => none
  | fuel+1,pc,facts,rules =>
    match hit : q.code[pc]? with
    | some (.jump dst) => do
      let ⟨last,proof⟩ ← walk d q target fuel dst facts rules
      return ⟨last,.jump hit proof⟩
    | item => match rules with
      | [] => if h : target ⊆ facts then some ⟨pc,.done h⟩ else none
      | r::rs =>
        match item with
        | some (.step op yes _) => do
          if op_ : product op = r.op d then
            if ok : r.needs d ⊆ facts ∧ (r.write d).1 < q.decl.slots.length then
              let ⟨last,tail⟩ ← walk d q target fuel yes (facts.put (r.write d)) rs
              return ⟨last,.step hit op_ ok.1 ok.2 tail⟩
          if kept : canRetain r then
            let ⟨last,tail⟩ ← walk d q target fuel pc facts rs
            return ⟨last,.keep kept tail⟩
          match op with
          | .cmp .le (.reg i) (.lit n) =>
            let (_,w) ← r.scale? d
            if ok : r.scale? d = some (i,w) ∧ r.needs d ⊆ facts ∧
                0 < w.toNat ∧ (2^64 - 1) / w.toNat ≤ n.toNat then
              let ⟨last,tail⟩ ← walk d q target fuel yes facts (r::rs)
              return ⟨last,.limit ok.1 ok.2.1 hit ok.2.2.1 ok.2.2.2 tail⟩
            none
          | .bin .mulHi dst (.reg i) (.lit w) =>
            if ok : r.scale? d = some (i,w) ∧ r.needs d ⊆ facts ∧
                dst < q.decl.slots.length ∧ dst ∉ facts.map Prod.fst then
              match zero : q.code[yes]? with
              | some (.step op next _) =>
                if h : op = .cmp .eq (.reg dst) (.lit 0) then
                  let ⟨last,tail⟩ ← walk d q target fuel next facts (r::rs)
                  return ⟨last,.scaled ok.1 ok.2.1 hit (h ▸ zero) ok.2.2.1 ok.2.2.2 tail⟩
                none
              | _ => none
            else none
          | .set dst (.reg src) =>
            let row := Rule.aliasRow dst src
            if ok : row.needs d ⊆ facts ∧ dst < q.decl.slots.length then
              let ⟨last,tail⟩ ← walk d q target fuel yes (facts.put (row.write d)) (r::rs)
              return ⟨last,.alias (r := row) rfl (fun _ => True.intro) hit ok.1 ok.2 tail⟩
            let alias := Rule.alias dst src (src == d.counter)
            if ok : alias.needs d ⊆ facts ∧ dst < q.decl.slots.length then
              let ⟨last,tail⟩ ← walk d q target fuel yes (facts.put (alias.write d)) (r::rs)
              return ⟨last,.alias (r := alias) rfl (fun _ => True.intro) hit ok.1 ok.2 tail⟩
            none
          | _ => none
        | _ => none

def route [DecidableEq Op] (d : Plan) (q : CheckedProc) (target : Facts) (pc : Nat) (before : Facts) (rs : List Rule) :=
  walk d q target (q.code.size + rs.length + 1) pc before rs

def Plan.test (d : Plan) : Op := .cmp .lt (.reg d.counter) (.reg d.limit)

def regional : AmbientOp → Bool
  | .expressionCall _ _ .region | .expressionCall _ _ .orderedRegion => true
  | _ => false

def Plan.declared (d : Plan) (op : AmbientOp) : Prop := regional op ∧ Formula.program? op = some d.operation

def Plan.signature (d : Plan) := d.args.map fun
  | .view => (Ty.bytes,true)
  | .edit => (.mutbytes,true)
  | .word => (.word,true)
  | .scalar => (.fp d.p,true)
  | .empty => (if d.typed then .fp d.p else .word,false)

def Plan.aligned (d : Plan) (q : CheckedProc) :=
  q.decl.args.map (fun a => (a.ty.byteCarrier,a.live)) = d.signature ∧
  d.args[d.output]? = some .empty ∧ d.args.length ≤ d.next ∧ d.next < q.decl.slots.length ∧
  q.decl.locals[d.next-d.args.length]?.all (·.byteSource.isNone)

structure ServiceCall (d : Plan) (p : Checked) (q : CheckedProc) where
  call : Nat
  key : String
  callee : CheckedProc
  op : AmbientOp
  cont : Nat
  refused : Nat
  invoke : q.code[call]? = some (.step (.call key [] d.ids []) cont refused)
  resolved : Machine.findProc p key = .ok callee
  leaf : callee.decl.nativeLeaf = some (.ambient op)
  meaning : d.declared op
  separate : d.next ∉ d.kept.map Prod.fst

structure Cycle (d : Plan) (p : Checked) (q : CheckedProc) extends ServiceCall d p q where
  head : Nat
  yes : Nat
  done : Nat
  parameter : (d.limit,Atom.word d.limit) ∈ d.context
  condition : q.code[head]? = some (.step d.test yes done)
  reads : Walk d q yes d.invariant d.read call d.request
  back : Walk d q cont d.response d.commit head (d.invariant .advance)

structure Code (d : Plan) (p : Checked) (q : CheckedProc) extends Cycle d p q where
  ret : Nat
  aligned : d.aligned q
  begin_ : Walk d q 0 d.intro [.seed,.init] head d.invariant
  write : Walk d q done d.invariant [.publish] ret d.observation
  finish : q.code[ret]? = some (.ret true)

instance : CoeHead (Code d p q) (Cycle d p q) := ⟨Code.toCycle⟩

instance : CoeHead (Cycle d p q) (ServiceCall d p q) := ⟨Cycle.toServiceCall⟩

end Vive.Core.Reference.Ambient.Region
