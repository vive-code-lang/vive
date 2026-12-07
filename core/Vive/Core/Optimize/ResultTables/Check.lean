-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

inductive Stop (q : CheckedProc) : Nat → Nat → Prop where
  | same : Stop q dest dest
  | ret (a : q.code[pc]? = some (.ret ok)) (b : q.code[dest]? = some (.ret ok)) : Stop q pc dest

def stop? (q : CheckedProc) (pc dest : Nat) : Option (PLift (Stop q pc dest)) :=
  if same : pc = dest then some ⟨by subst pc; exact .same⟩ else
  match a : q.code[pc]?, b : q.code[dest]? with
  | some (.ret x),some (.ret y) => if h : x = y then some ⟨.ret a (h ▸ b)⟩ else none
  | _,_ => none

abbrev Finish := Nat → Nat → Prop
abbrev Find (ends : Finish) := (pc dest : Nat) → Option (PLift (ends pc dest))

inductive Tail (q : CheckedProc) (ends : Finish) (dest : Nat) : Nat → Writes → Nat → Prop where
  | done (last : ends pc dest) : Tail q ends dest pc [] n
  | jump (site : q.code[pc]? = some (.jump next)) (rest : Tail q ends dest next writes n) :
      Tail q ends dest pc writes (n+1)
  | store (site : q.code[pc]? = some (.step (.set dst (.lit value)) next no)) (rest : Tail q ends dest next writes n) :
      Tail q ends dest pc ((dst,value)::writes) (n+1)

def tail? (q : CheckedProc) (finish : Find ends) (dest pc : Nat) (ws : Writes) :
    (n : Nat) → Option (PLift (Tail q ends dest pc ws n))
  | 0 => none
  | n+1 => do
    if empty : ws = [] then
      if let some t := finish pc dest then return ⟨empty ▸ .done t.down⟩
      guard (pc != dest)
    match h : q.code[pc]? with
    | some (.jump next) =>
      let t ← tail? q finish dest next ws n
      return ⟨.jump h t.down⟩
    | some (.step (.set dst (.lit c)) next _) =>
      match ws with
      | w::rest =>
        if same : (dst,c) = w then
          let t ← tail? q finish dest next rest n
          return ⟨same ▸ .store h t.down⟩
        else none
      | [] => none
    | _ => none

inductive Route (q : CheckedProc) (ends : Finish) (p : Plan) (key : UInt64) : Bool → Nat → Nat → Prop where
  | end_ (tail : Tail q ends (p.outcome key).1 pc (p.outcome key).2 n) : Route q ends p key false pc n
  | jump (site : q.code[pc]? = some (.jump next)) (rest : Route q ends p key false next n) :
      Route q ends p key false pc (n+1)
  | test (site : Comparison q pc p.slot k yes no) (rest : Route q ends p key false (if key == k then yes else no) n) :
      Route q ends p key first pc (n+1)

private def covered (p : Plan) (seen : Std.HashSet UInt64) :=
  Nat.all p.data.words.size fun i _ =>
    decide (UInt64.ofNat i + p.base ∈ seen ∨ p.decode p.data.words[i] = p.fallback)

private theorem defaulted (h : covered p seen) (passed : key ∉ seen) : p.outcome key = p.fallback := by
  by_cases valid : (key-p.base).toNat < p.data.words.size
  · let i : Fin p.data.words.size := ⟨_,valid⟩
    rw [covered,Nat.all_eq_finRange_all] at h
    have mem : i ∈ List.finRange p.data.words.size := List.mem_ofFn.mpr ⟨i,rfl⟩
    have atKey := of_decide_eq_true (List.all_eq_true.mp h i mem)
    simp only [i,UInt64.ofNat_toNat,UInt64.sub_add_cancel] at atKey
    exact (inside p key valid).trans (atKey.resolve_left passed)
  · exact outside p key valid

private def routes? (q : CheckedProc) (finish : Find ends) (p : Plan) (seen : Std.HashSet UInt64) (first : Bool) (pc : Nat) :
    (n : Nat) → Option (PLift (∀ key ∉ seen, Route q ends p key first pc n))
  | 0 => none
  | n+1 => do
    if h : first = false ∧ pc = p.miss then
      let done ← tail? q finish p.fallback.1 pc p.fallback.2 (n+1)
      if ok : covered p seen then
        return ⟨fun key passed => h.1 ▸ .end_ (by rw [defaulted ok passed]; exact done.down)⟩
      else none
    if let some t := test? q pc then
      if same : t.slot = p.slot then
        let k := t.key
        let arm ← tail? q finish (p.outcome k).1 t.yes (p.outcome k).2 n
        let rest ← routes? q finish p (seen.insert k) false t.no n
        return ⟨by
          intro key passed
          apply Route.test (same ▸ t.site)
          by_cases hit : key = k
          · subst key
            simpa [k] using Route.end_ (p:=p) (key:=k) arm.down
          · have remaining : key ∉ seen.insert k := by simp [Std.HashSet.mem_insert,Ne.symm hit,passed]
            simpa [show key ≠ t.key from hit] using rest.down key remaining⟩
    if h : first = false then
      match site : q.code[pc]? with
      | some (.jump next) =>
        let rest ← routes? q finish p seen false next n
        return ⟨fun key passed => h ▸ .jump site (rest.down key passed)⟩
      | _ => none
    else none

def Claim (q : CheckedProc) (pc : Nat) (p : Plan) (ends := Stop q) :=
  ∀ key, Route q ends p key true pc q.code.size

def inspect? (q : CheckedProc) (finish : Find ends) (pc : Nat) (p : Plan) : Option (PLift (Claim q pc p ends)) := do
  let all_ ← routes? q finish p {} true pc q.code.size
  return ⟨fun key => all_.down key Std.HashSet.not_mem_empty⟩

def checked? (q : CheckedProc) := inspect? q (stop? q)

end Vive.Core.ResultTables
