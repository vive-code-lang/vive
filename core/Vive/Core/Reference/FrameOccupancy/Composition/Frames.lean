-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Check.Live
import Vive.Core.Loans.Search
import Vive.Analysis.Reachable.Fold
import Vive.Core.Check.SlotNames
import Vive.Core.IR.ExitMasks

/-! Frame facts at program points and across ordinary calls. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

private def Basis.actual (actuals : Facts) : Basis → Option (List Basis)
  | .root i => actuals[i]!.root
  | .payload i => actuals[i]!.payload

def Fact.subst (actuals : Facts) : Fact → Fact
  | .input j _ => actuals[j]!
  | .loan needs shape => Fact.relate (Basis.collect (Basis.actual actuals) needs) shape
  | other => other

/-- Read every substituted origin from the pre-call frame. Apply physical
    return writes in declaration order, even if actual arguments repeat. -/
def resume (a : Facts) (xs : List Nat) (out : Facts) : Facts :=
  let input := gatherArgs a xs
  Analysis.Indexed.foldl xs (clear a xs) fun f j i => f.set! i (out[j]!.subst input)

def Fits (records : List Record) (d : Proc) (actuals : Facts) : Prop :=
  actuals.size = d.args.length ∧ ∀ i : Fin d.args.length,
    actuals[i.val]!.present = some d.args[i].live ∧
    (d.args[i].live = true → d.args[i].ty.isByteView = true → actuals[i.val]! = .bytes) ∧
    (d.args[i].live = true → actuals[i.val]!.fits (layout records d.args[i].ty))

private instance (d : Proc) (a : Facts) : Decidable (Fits records d a) := by
  let slots := d.args.toArray
  have atSlot (i : Fin d.args.length) : d.args[i] = slots[i.val]! := by simp [slots]
  unfold Fits
  simp only [atSlot]
  rw [show d.args.length = slots.size by simp [slots]]
  infer_instance

def initial (records : List Record) (d : Proc) (s : Live) : Facts :=
  let args := d.args.toArray
  let locals := d.locals.toArray
  s.mapIdx fun i held => match held.present with
    | none => .unknown
    | some false => .vacant
    | some true => if i < args.size then
        let ty := args[i]!.ty
        let shape := layout records ty
        match ty with
        | .ref _ | .slice _ => .input i shape
        | .named .. => .loan [.payload i] shape
        | _ => Fact.store shape
      else match locals[i-args.size]!.byteSource with
        | some (.input j) => Fact.store (layout records args[j]!.ty)
        | _ => .bytes

def sharedLoan (s : Slot) := s.ty matches .ref _ | .slice _

/-- Byte-view grants use the separate descriptor and backing rules.
    A product or variant can carry a typed loan. -/
def carries (d : Proc) (s : Slot) (j : Nat) : Bool :=
  (s.ty matches .named ..) && (d.args[j]?).any sharedLoan

/-- An initially live unscoped reference is returned unchanged. For a
    loan, keep the input bases so a caller can recover a common anchor. -/
def occupied (records : List Record) (d : Proc) (slot : Slot) (i : Nat) (roots : List Nat) : Fact :=
  let shape := layout records slot.ty
  match roots with
  | [] => if sharedLoan slot && slot.live then .input i shape else Fact.store shape
  | j :: rest =>
    if sharedLoan slot || (rest.isEmpty && carries d slot j && !plain records shape) then
      .loan (roots.flatMap (bases records d)) shape
    else Fact.store shape

private def incomingLoan (a : Slot) := a.live && sharedLoan a

/-- Follow every alternative through borrowed locals. A temporary with
    its own storage cannot witness a projection from an entry slot. -/
private def original (records : List Record) (read : Ordinals d) (s : Live)
    (known : Array (List Nat)) (roots : List Nat) :=
  -- A previously resolved chain can go straight to its unique input.
  let parents i := match known[i]? with
    | some [j] => [j]
    | _ => CoveredBy.Search.parentsOf s i
  let incoming i := (d.args[i]?).any incomingLoan
  if roots.all (fun i => incoming i && (parents i).isEmpty) then roots else
  let next (row : Nat × List Nat) : Except String (List Nat) :=
    let (i,ps) := row
    let ok := if ps.isEmpty then incoming i else !plain records (layout records (read.val i).ty)
    if ok then .ok ps else .error "loan backed by local storage"
  let keep found (row : Nat × List Nat) := if row.2.isEmpty then row.1 :: found else found
  match Analysis.Reachable.foldFromRoots roots (fun i => (i,parents i)) next keep [] with
  | .ok kept => kept.value
  | .error _ => []

@[inline] def observedWith (records : List Record) (d : Proc) (read : Ordinals d)
    (full : Nat → List Nat → Fact) (hasRoot : Bool) (s : Live) : Facts :=
  let roots := if !hasRoot then #[] else
    s.foldl (init := Array.emptyWithCapacity s.size) fun known held =>
      known.push <| if held.present == some true then
        original records read s known (CoveredBy.Search.parentsOf s known.size)
      else []
  s.mapIdx fun i held => match held.present with
    | none => if held matches .partitioned .. then .vacant else .possible (layout records (read.val i).ty)
    | some false => .vacant
    -- A loan rooted in a temporary retains its shape without claiming
    -- a projection from an immutable entry argument.
    | some true => full i (roots[i]?.getD [])

def observed (records : List Record) (d : Proc) (s : Live)
    (read : Ordinals d := .ofArray d d.slots.toArray rfl) : Facts :=
  observedWith records d read (fun i => occupied records d (read.val i) i) (d.args.any incomingLoan) s

def result (records : List Record) (d : Proc) (i : Nat) (arg : Slot) (live : Bool) : Fact :=
  if live then
    let resolve name := (slotIndex d name).toOption
    let roots := if sharedLoan arg then (arg.origins.bind fun o => o.roots.mapM resolve).getD []
      else (arg.exactRoot?.bind resolve).toList
    occupied records d arg i roots
  else .vacant

def localOutput (records : List Record) (s : Slot) : Fact :=
  let optional := Fact.possible (layout records s.ty)
  if (s.canForget || s.byteSource.isSome) && Ownership.disposable records optional then optional else .vacant

def outputs (records : List Record) (d : Proc) (ok : Bool) : Facts :=
  let args := d.args.toArray
  d.withExitMask ok args.size fun kept =>
    args.mapIdx (fun i arg => result records d i arg (kept arg.name)) ++
      d.locals.toArray.map (localOutput records)

def Outputs (records : List Record) (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) :=
  Matches records args (outputs records d ok) slots

def Supply (records : List Record) (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) : Prop :=
  Inputs records d args → Outputs records d args ok slots

abbrev Rows := Array (Option Live)
def state (rows : Rows) (i : Nat) : Live := rows[i]?.join.getD #[]
def factsAt (records : List Record) (d : Proc) (rows : Rows) (i : Nat) := observed records d (state rows i)

@[inline] private def memo (n : Nat) (read : Nat → α) : { cached : Nat → α // cached = read } :=
  let table := Array.ofFn fun i : Fin n => Thunk.mk fun _ => read i
  ⟨fun i => if h : i < table.size then table[i].get else read i, by
    funext i
    split <;> simp [table,Thunk.get]⟩

/-- Reuse the facts about occupied slots unless a loan has a specific
    incoming root. Sequential scans can discard each row after use. -/
@[inline] def indexedFacts (records : List Record) (d : Proc) (rows : Rows) (read : Ordinals d) :
    { facts : Nat → Facts // facts = factsAt records d rows } :=
  let hasRoot := d.args.any incomingLoan
  let full i := occupied records d (read.val i) i
  let live := memo d.slotCount fun i => full i []
  let cached (i : Nat) (roots : List Nat) := if roots.isEmpty then live.val i else full i roots
  have same : cached = full := by
    funext i root
    cases root <;> simp [cached,live.property]
  ⟨fun i => observedWith records d read cached hasRoot (state rows i), by
    funext i
    simp [same,full,factsAt,observed,hasRoot,Ordinals.eq_direct]⟩

/-- A successor can have many incoming edges. Build its frame once. -/
def snapshot (records : List Record) (d : Proc) (rows : Rows) (read : Ordinals d) :
    { facts : Nat → Facts // facts = factsAt records d rows } :=
  let atPC := indexedFacts records d rows read
  let table := memo rows.size atPC.val
  ⟨table.val,table.property.trans atPC.property⟩

end Vive.Core.Reference.FrameOccupancy.Composition
