-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Core.Optimize.ResultTables.Plan

/-! Replay the dispatch once, checking each literal against its row.
    At the default exit every enabled result must have appeared in a
    comparison. Together these checks cover all input words. -/
namespace Vive.Core.ResultTables

def Field.extract (f : Field) (word : UInt64) :=
  let bits := if f.shift == 0 then word else IR.Bin.shr.eval word (UInt64.ofNat f.shift)
  if f.mask == UInt64.ofNat (2^64-1) then bits else bits &&& f.mask

def Plan.decode (p : Plan) (value : UInt64) : Nat × Writes :=
  if p.holes && value == 0 then (p.miss,[]) else
    let word := if p.bias then value-1 else value
    (p.hit,p.fields.map fun f => (f.slot,f.extract word))

def Plan.position (p : Plan) (key : UInt64) :=
  let i := (key-p.base).toNat
  if p.total then min i p.last else i

def Plan.value (p : Plan) (i : Nat) :=
  (p.data.words[i]?).elim (p.miss,[]) p.decode

def Plan.fallback (p : Plan) :=
  if p.total then p.value p.last else (p.miss,[])

def Plan.outcome (p : Plan) (key : UInt64) := p.value (p.position key)

private theorem inside (p : Plan) (key : UInt64) (ok : (key-p.base).toNat < p.data.words.size) :
    p.outcome key = p.decode p.data.words[(key-p.base).toNat] := by
  have le : (key-p.base).toNat ≤ p.last := by unfold Plan.last; omega
  simp [Plan.outcome,Plan.position,Nat.min_eq_left le,Plan.value,ok]

private theorem outside (p : Plan) (key : UInt64) (bad : ¬ (key-p.base).toNat < p.data.words.size) :
    p.outcome key = p.fallback := by
  have le : p.last ≤ (key-p.base).toNat := by unfold Plan.last; omega
  unfold Plan.outcome Plan.position Plan.fallback
  dsimp only
  cases p.total
  · simp [Plan.value,getElem?_neg p.data.words (key-p.base).toNat bad]
  · simp [Nat.min_eq_right le]

abbrev Finish := Nat → Nat → Prop
abbrev Find (ends : Finish) := (pc dest : Nat) → Option (PLift (ends pc dest))

inductive Tail (q : CheckedProc) (ends : Finish) (dest : Nat) : Nat → Writes → Nat → Prop where
  | done (last : ends pc dest) : Tail q ends dest pc [] n
  | jump (site : q.code[pc]? = some (.jump next)) (rest : Tail q ends dest next writes n) :
      Tail q ends dest pc writes (n+1)
  | store (site : q.code[pc]? = some (.step (.set dst (.lit value)) next no)) (rest : Tail q ends dest next writes n) :
      Tail q ends dest pc ((dst,value)::writes) (n+1)

def tail? (q : CheckedProc) (finish : Find ends) (dest pc : Nat) (ws : Writes) (fuel : Nat) :=
  walk pc ws fuel id
where
  walk {goal : Prop} (pc : Nat) (ws : Writes) :
      (n : Nat) → (Tail q ends dest pc ws n → goal) → Option (PLift goal)
    | 0,_ => none
    | n+1,close =>
      let done := if empty : ws = [] then
        (finish pc dest).map fun t => PLift.up (close (empty ▸ .done t.down))
      else none
      if done.isSome || ws.isEmpty && pc == dest then done
      else match h : q.code[pc]?, ws with
      | some (.jump next),ws => walk next ws n fun rest => close (.jump h rest)
      | some (.step (.set dst (.lit c)) next _), (slot,v)::more =>
        if same : dst = slot ∧ c = v then
          walk next more n fun rest => close (same.1 ▸ same.2 ▸ .store h rest)
        else none
      | _,_ => none

inductive Route (q : CheckedProc) (ends : Finish) (p : Plan) (key : UInt64) : Bool → Nat → Nat → Prop where
  | end_ (tail : Tail q ends (p.outcome key).1 pc (p.outcome key).2 n) : Route q ends p key false pc n
  | jump (site : q.code[pc]? = some (.jump next)) (rest : Route q ends p key false next n) :
      Route q ends p key false pc (n+1)
  | test (site : Comparison q pc p.slot k yes no) (rest : Route q ends p key false (if key == k then yes else no) n) :
      Route q ends p key first pc (n+1)

private abbrev Covered (p : Plan) (seen : Std.HashSet UInt64) :=
  Certification.Every p.data.words fun i word => UInt64.ofNat i + p.base ∈ seen ∨ p.decode word = p.fallback

private theorem defaulted (h : Covered p seen) (passed : key ∉ seen) : p.outcome key = p.fallback := by
  by_cases valid : (key-p.base).toNat < p.data.words.size
  · have atKey := h (Array.getElem?_eq_getElem valid)
    simp only [UInt64.ofNat_toNat,UInt64.sub_add_cancel] at atKey
    exact (inside p key valid).trans (atKey.resolve_left passed)
  · exact outside p key valid

def Claim (q : CheckedProc) (pc : Nat) (p : Plan) (ends := Stop q) :=
  ∀ key, Route q ends p key true pc q.code.size

/-- Keep the proof from the current comparison back to the head in
    Prop, so the reader can follow the miss edge in constant stack space. -/
def inspect? (q : CheckedProc) (finish : Find ends) (pc : Nat) (p : Plan) : Option (PLift (Claim q pc p ends)) :=
  walk {} true pc q.code.size fun all_ key => all_ key Std.HashSet.not_mem_empty
where
  walk {goal : Prop} (seen : Std.HashSet UInt64) (first : Bool) (pc : Nat) :
      (n : Nat) → ((∀ key ∉ seen, Route q ends p key first pc n) → goal) → Option (PLift goal)
    | 0,_ => none
    | n+1,close => do
      if h : first = false ∧ pc = p.miss then
        let done ← tail? q finish p.fallback.1 pc p.fallback.2 (n+1)
        if ok : Covered p seen then
          return ⟨close fun key passed => h.1 ▸ .end_ (by rw [defaulted ok passed]; exact done.down)⟩
        else none
      else match test? q pc with
      | some t =>
        if same : t.slot = p.slot then
          let row := p.outcome t.key
          let arm ← tail? q finish row.1 t.yes row.2 n
          walk (seen.insert t.key) false t.no n fun rest => close <| by
            intro key passed
            apply Route.test (same ▸ t.site)
            by_cases hit : key = t.key <;> simp [hit]
            · exact .end_ arm.down
            · exact rest key (by simp [Std.HashSet.mem_insert,Ne.symm hit,passed])
        else none
      | none =>
        if h : first = false then
          match site : q.code[pc]? with
          | some (.jump next) =>
            walk seen false next n fun rest =>
              close fun key passed => h ▸ .jump site (rest key passed)
          | _ => none
        else none

def checked? (q : CheckedProc) := inspect? q (stop? q)

end Vive.Core.ResultTables
