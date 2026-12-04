-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Requires.Projection

namespace Vive.Core.Reference.Provider.Requires

abbrev gather (s : Slots) (xs : List Nat) := (xs.map (fun i => s[i]!)).toArray
abbrev putBack (s : Slots) (xs : List Nat) (out : Slots) := restoreArgs (moveArgs s xs) xs out

inductive Returned (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots) :
    Bool → Slots → List Reply → Prop
  | managed {path : Interleaving.Hosted.Path p policy q (entrySlots q args) pc slots}
      (body : Trail path calls) (ret : q.code[pc]? = some (.ret ok)) :
      Returned p policy q args ok slots calls
  | native (impl : q.decl.nativeLeaf = some leaf) (staging : Interleaving.Hosted.Supply p q.decl args ok slots) :
      Returned p policy q args ok slots [⟨leaf,args,ok,slots⟩]

def ordinary (op : Op) := !canRefuse op && !(op matches .call .. | .choice | .protocol .. | .bank ..)

abbrev Assertion := Nat → Slots → List Reply → Prop

/-- A rule is a local verification condition on the interpreter's
    own result. The call rule uses the complete callee transcript. -/
inductive Rule (p : Checked) (policy : RunPolicy) (condition : Reply → Prop) (inv : Assertion) (i : Nat) :
    Instr → Prop
  | ret : Rule p policy condition inv i (.ret ok)
  | jump (continues : ∀ s log, inv i s log → inv dst s log) : Rule p policy condition inv i (.jump dst)
  | op (plain : ordinary op = true)
      (continues : ∀ s log m out, inv i s log → runOp policy s m op = .ok out →
        inv (if out.ok then y else n) out.slots log) :
      Rule p policy condition inv i (.step op y n)
  | call (continues : ∀ s log child status slots replies, inv i s log → p.findProc? name = some child →
        Returned p policy child (gather s xs) status slots replies → (∀ r ∈ replies, condition r) →
        inv (if status then y else n) (putBack s xs slots) (log ++ replies)) :
      Rule p policy condition inv i (.step (.call name ts xs []) y n)

theorem Trail.verify {path : Interleaving.Hosted.Path p policy q start pc s}
    (seen : Trail path log) (good : ∀ r ∈ log, condition r)
    (entry : inv 0 start []) (step : ∀ (i : Nat) ins, q.code[i]? = some ins → Rule p policy condition inv i ins) :
    inv pc s log := by
  induction seen with
  | entry => exact entry
  | @jump _ _ _ _ _ _ _ site _ ih =>
    cases step _ _ site with
    | jump h => exact h _ _ (ih good entry step)
  | @op _ _ _ _ _ _ _ _ _ site _ _ ran _ ih =>
    cases step _ _ site with
    | op _ h => exact h _ _ _ _ (ih good entry step) ran
    | call _ => contradiction
  | @denied _ _ _ _ _ _ _ _ _ site can _ _ =>
    cases step _ _ site with
    | op plain _ => simp [ordinary,can] at plain
    | call _ => contradiction
  | @scheduled _ _ _ _ _ _ _ _ _ site _ _ act _ _ =>
    cases act <;> cases step _ _ site <;> contradiction
  | @refused _ _ _ _ _ _ _ _ _ _ _ _ _ site _ _ _ =>
    cases step _ _ site; contradiction
  | @call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ prep found _ ret _ called ih _ =>
    cases step _ _ site with
    | op _ _ => contradiction
    | call h =>
      rw [prepare_empty] at prep
      cases prep
      exact h _ _ _ _ _ _ (ih (fun r m => good r (List.mem_append_left _ m)) entry step)
        (Checked.findProc?_eq _ _ ▸ found) (.managed called ret) (fun r m => good r (List.mem_append_right _ m))
  | @native _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site _ prep found _ given impl ih =>
    cases step _ _ site with
    | op _ _ => contradiction
    | call h =>
      rw [prepare_empty] at prep
      cases prep
      exact h _ _ _ _ _ _ (ih (fun r m => good r (List.mem_append_left _ m)) entry step)
        (Checked.findProc?_eq _ _ ▸ found) (.native impl given) (fun r m => good r (List.mem_append_right _ m))

def Rules (p : Checked) (policy : RunPolicy) (condition : Reply → Prop) (inv : Assertion) :
    Nat → List Instr → Prop
  | _, [] => True
  | i,x::xs => Rule p policy condition inv i x ∧ Rules p policy condition inv (i+1) xs

theorem Rules.at (proof : Rules p policy condition inv n xs) (site : xs[i]? = some ins) :
    Rule p policy condition inv (n+i) ins := by
  induction xs generalizing n i with
  | nil => simp at site
  | cons _ tail ih =>
    cases i
    · cases site; exact proof.1
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih proof.2 site

theorem Rules.checked {q : CheckedProc} (proof : Rules p policy condition inv 0 code)
    (compiled : q.code = code.toArray) (i : Nat) (ins : Instr) (site : q.code[i]? = some ins) :
    Rule p policy condition inv i ins := by
  rw [compiled,List.getElem?_toArray] at site
  simpa using proof.at site

theorem Rule.pull (r : Rule p policy condition inv (point i) (Projection.rename point ins)) :
    Rule p policy condition (fun pc => inv (point pc)) i ins := by
  cases ins with
  | fault => cases r
  | ret => exact .ret
  | jump => cases r; exact .jump (by assumption)
  | step =>
    cases r with
    | op plain next =>
      refine .op plain ?_
      intro s log m out ok run
      have h := next s log m out ok run
      cases e : out.ok <;> simpa only [e,Bool.false_eq_true,↓reduceIte] using h
    | call next =>
      refine .call ?_
      intro s log child tag slots replies ok found ret good
      have h := next s log child tag slots replies ok found ret good
      cases tag <;> exact h

theorem Rules.project (proof : Rules p policy condition inv 0 code) (map : Projection actual code)
    (i : Nat) (ins : Instr) (site : actual[i]? = some ins) :
    Rule p policy condition (fun pc => inv (map.point pc)) i ins := by
  rcases map.matched i ins site with expected | jump
  · apply Rule.pull
    simpa using proof.at expected
  · cases ins <;> try contradiction
    exact .jump (fun s log h => by rw [←beq_iff_eq.mp jump]; exact h)

structure Binding (p : Checked) (name : String) (leaf : NativeLeaf) where
  proc : CheckedProc
  hit : p.findProc? name = some proc
  native : proc.decl.nativeLeaf = some leaf
  body : proc.code = #[]
  slot : Slot
  key : proc.decl.args[0]? = some slot
  live : slot.live = true
  kept : proc.decl.liveOnExit true slot = true

theorem Binding.reply (b : Binding p name leaf) (resolved : p.findProc? name = some q)
    (returned : Returned p policy q args true out log) :
    log = [⟨leaf,args,true,out⟩] ∧ out[0]! = args[0]! := by
  cases b.hit.symm.trans resolved
  cases returned with
  | managed _ ret => simp [b.body] at ret
  | native impl staged =>
    cases b.native.symm.trans impl
    obtain ⟨_,_,rfl⟩ := staged
    exact ⟨rfl,by simp [commit_at b.key,b.live,b.kept]⟩

theorem gather_at {i j : Nat} (s : Slots) (xs : List Nat) (asgn : xs[j]? = some i) : (gather s xs)[j]! = s[i]! := by
  simp only [CallInventory.value_eq_join,gather,List.getElem?_toArray,List.getElem?_map,asgn,Option.map,Option.join,Option.bind,id]

theorem putBack_at (s out : Slots) (xs : List Nat) (atArg : xs[j]? = some i)
    (last : i ∉ xs.drop (j+1)) (bound : i < s.size) : (putBack s xs out)[i]! = out[j]! := by
  obtain ⟨inside,hit⟩ := List.getElem?_eq_some_iff.mp atArg
  have layout : xs.take j ++ i :: xs.drop (j+1) = xs := by
    rw [← hit, ← List.drop_eq_getElem_cons inside,List.take_append_drop]
  have eq := Range.restore_last_actual (moveArgs s xs) out (xs.take j) (xs.drop (j+1)) i
    (by simpa only [moveArgs_size] using bound) last
  rw [layout] at eq
  rw [CallInventory.value_eq_join,putBack,eq]
  simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)]

theorem putBack_other (s out : Slots) (xs : List Nat) (away : i ∉ xs) :
    (putBack s xs out)[i]! = s[i]! := by
  rw [CallInventory.value_eq_join,putBack,Range.call_other _ _ _ _ away,← CallInventory.value_eq_join]

theorem entry_at (q : CheckedProc) (args : Slots) (h : i < args.size) : (entrySlots q args)[i]! = args[i]! := by
  rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_left h,← CallInventory.value_eq_join]

structure Body (p : Checked) (name : String) (code : List Instr) (locals : Nat) where
  proc : CheckedProc
  found : p.findProc? name = some proc
  plain : proc.decl.nativeLeaf = none
  layout : Projection proc.code code
  space : locals ≤ proc.decl.locals.length

def exits (code : List Instr) : List Nat :=
  (code.zipIdx.filter (fun x => x.1 matches .ret true)).map Prod.snd

theorem Body.apply (b : Body p name code locals) (site : p.findProc? name = some q)
    (finished : Returned p policy q args true slots log) (good : ∀ r ∈ log, condition r)
    (rules : Rules p policy condition inv 0 code) (entry : inv 0 (entrySlots b.proc args) [])
    (exit : exits code = [pc]) : inv pc slots log := by
  cases b.found.symm.trans site
  cases finished with
  | native impl _ => rw [b.plain] at impl; contradiction
  | @managed i _ _ _ _ path ret =>
    have last : b.layout.point i ∈ exits code := by
      apply List.mem_map.mpr
      refine ⟨(.ret true,b.layout.point i),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
      exact List.mem_zipIdx_iff_getElem?.mpr (b.layout.returns ret)
    simp only [exit,List.mem_singleton] at last
    have init : inv (b.layout.point 0) (entrySlots b.proc args) [] := by rw [b.layout.first]; exact entry
    rw [←last]
    exact path.verify good init (rules.project b.layout)

def body? [DecidableEq Instr] (p : Checked) (name : String) (code : List Instr) (locals : Nat) :
    Option (Body p name code locals) :=
  match hit : p.findProc? name with
  | none => none
  | some q =>
    if h : q.decl.nativeLeaf.isNone ∧ locals ≤ q.decl.locals.length then do
      return ⟨q,hit,Option.isNone_iff_eq_none.mp h.1,←projection? q.code code,h.2⟩
    else none

def external? (p : Checked) (name symbol : String) : Option (Binding p name (.external symbol)) :=
  match hit : p.findProc? name with
  | none => none
  | some q =>
    match native : q.decl.nativeLeaf, key : q.decl.args[0]? with
    | some (.external sym), some slot =>
      if h : sym = symbol ∧ q.code.size = 0 ∧ slot.live ∧ q.decl.liveOnExit true slot then
        some ⟨q,hit,by simpa [h.1] using native,Array.size_eq_zero_iff.mp h.2.1,slot,key,h.2.2.1,h.2.2.2⟩
      else none
    | _,_ => none

end Vive.Core.Reference.Provider.Requires
