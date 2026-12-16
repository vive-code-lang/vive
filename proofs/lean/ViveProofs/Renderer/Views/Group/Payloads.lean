-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Transition
import Vive.Core.Reference.Typing.Aggregate

namespace ViveProofs.Renderer.Views
open Vive C.Views in
/-- Copying either C Boolean value agrees with assignment conversion. -/
theorem copyBoolean (dst : flag? vars p = some i) (src : flag? vars q = some j)
    (target : field? vars p = some i) (operand : field? vars q = some j)
    (s : C.Views.Slots) (bound : i < s.size) (b : Bool)
    (hit : s[j]? = some (some (.word (if b then 1 else 0)))) :
    Compound.step vars s (.copy p q l) = (do
      let x ← value (lookup vars s) (.load (.outer q))
      return (l,← putWord vars s p x)) := by
  have got : value (lookup vars s) (.load (.outer q)) = some (if b then 1 else 0) := by
    have no := (flagSlot src).2
    cases q with
    | field => simp [flag?] at src
    | name | deref =>
      cases b <;> simp [value,C.Scalar.Expr.eval,lookup,no,src,readWord,hit,toWord] <;> rfl
  have no := (flagSlot dst).2
  cases b <;> cases size : word32 vars i <;>
    simp [Compound.step,Compound.source,readField,Field.cell,operand,target,hit,got,putWord,no,dst,bound,guard,size,convert] <;> rfl

open Vive.Core Reference Typing Typed
open FrameOccupancy.Composition (family)
variable {p : Checked} {q : CheckedProc} {notes : Typing.Notes}

theorem productStep (form : RecordForms p.records ∧ WordTags p.records) (kind : family op = .product)
    (typed : WellTyped p root notes) (control : Dispatch p root notes)
    (here : Active p root notes policy q start pc s) (site : q.code[pc]? = some (.step op y n)) :
    ∃ out, runOp policy s m op = .ok out ∧ Active p root notes policy q start (if out.ok then y else n) out.slots := by
  have claim := here.position.reached
  have sig := (typed.atProc _ (reachable_typed typed claim).1).1.1
  obtain ⟨types,reads⟩ := local_operands typed claim site
  have st := here.physical.retire op
  obtain ⟨out,ran⟩ := (st.forget.facts (args:=#[])).runs (policy:=policy) (mem:=m)
    (Typed.ready (fun _ => form.1) sig types reads (by cases op <;> first | rfl | contradiction)
      (by cases op <;> first | rfl | contradiction))
  have step_ := st.product_step form.1 form.2 types reads ran kind
  refine ⟨out,ran,here.op typed control site ran ?_⟩
  cases ok : out.ok
  · exact st.refused ran ok
  · exact step_.success ok
end ViveProofs.Renderer.Views

namespace ViveProofs.Renderer.Views.Group.Payloads
open Vive Vive.Core Reference Native.ViewC.Group
open Reference.FrameOccupancy.Composition (ValuesAt)
open C.Views (placed)
open C.Views.Compound (make scatter)
variable {p : Checked} {texts : List String} {f : Member p texts}
variable {s : Slots} {m : Memory} {c : C.Views.Slots} {u : C.Views.Compound}
variable {vars : C.Views.Vars} {homes : Locations} {r : C.Scalar.Fields}
variable [Named homes vars]

private abbrev Matches (vars : C.Views.Vars) (homes : Locations) (s : C.Views.Slots)
    (m : Memory) (b : C.Views.Compound) (y n : Nat) (e : Effect) :=
  ∃ out, C.Views.Compound.step vars s b = some (C.label (if e.ok then y else n),out) ∧
    Storage vars.length m e.slots out homes ∧ Effects vars s out m m ∧ e.mem = m

omit [Named homes vars] in
private theorem clearAll (st : Storage len m s c homes) (ids : List Nat) :
    Storage len m (ids.foldl (fun row i => row.set! i none) s) c homes := by
  induction ids generalizing s with
  | nil => exact st
  | cons i _ ih => exact ih (st.clear i)

private theorem paired (x : C.Views.Field) : Holds m (fieldValue x) x.cell := by
  cases x with
  | word n => simpa [fieldValue,C.Views.Field.cell] using Holds.word (m := m) (x := n)
  | fields xs => simpa [fieldValue,C.Views.Field.cell] using Holds.aggregate (m := m) (xs := xs)

private theorem assigned (i : Nat) (x : C.Views.Field) : Effects vars c (c.set! i (some x.cell)) m m := by
  apply Effects.scalar
  cases x <;> simp [C.Views.Field.cell]

private theorem observed (link : Holds m v u_) (valid : Compound.field shape)
    (typed : FrameOccupancy.Composition.Shaped rs shape v) :
    ∃ x, fieldValue x = v ∧ x.cell = u_ := by
  cases link
  case word n => exact ⟨.word n,by simp [fieldValue],rfl⟩
  case aggregate xs => exact ⟨.fields xs,by simp [fieldValue],rfl⟩
  all_goals cases typed <;> cases valid

private theorem read (st : Storage vars.length m s c homes) (known : ValuesAt p.records f.proc.decl s)
    (slot : C.Views.field? vars a = some i) (valid : Compound.field (Compound.shapeAt f i))
    (src : liveAt s i = .ok v) :
    ∃ x, C.Views.readField c i = some x ∧ fieldValue x = v := by
  obtain ⟨_,hit,held⟩ := st.has (Workers.live_cell src)
    (Named.named _ (C.Views.named_index (Option.filter_eq_some.mp slot).1))
  obtain ⟨x,rfl,rfl⟩ := observed held valid (known i v src)
  exact ⟨x,by cases x <;> simp [C.Views.readField,C.Views.Field.cell,hit],rfl⟩

private theorem gather {ids : List Nat} (st : Storage vars.length m s c homes)
    (known : ValuesAt p.records f.proc.decl s)
    (types : ∀ j ∈ ids, Compound.field (Compound.shapeAt f j))
    (named : ∀ j ∈ ids, ∃ a, C.Views.field? vars a = some j)
    (sources : ids.mapM (liveAt s) = .ok vs) :
    ∃ xs, ids.mapM (C.Views.readField c) = some xs ∧ vs = xs.map fieldValue := by
  induction ids generalizing vs with
  | nil => cases sources; exact ⟨[],rfl,rfl⟩
  | cons i tail ih =>
    rw [List.mapM_cons] at sources
    obtain ⟨v,src,more⟩ := Result.bind_ok sources
    obtain ⟨rest,used,result⟩ := Result.bind_ok more
    cases Except.ok.inj result
    obtain ⟨a,slot⟩ := named i (.head _)
    obtain ⟨x,hit,rfl⟩ := read st known slot (types i (.head _)) src
    obtain ⟨xs,ok,rfl⟩ := ih (fun j h => types j (.tail _ h)) (fun j h => named j (.tail _ h)) used
    exact ⟨x :: xs,by simp [List.mapM_cons,hit,ok],rfl⟩

private theorem built (st : Storage vars.length m s c homes) (known : ValuesAt p.records f.proc.decl s)
    (base : C.Views.aggregate? vars r.base = some i) (keys : C.Views.Compound.keys vars r = some ids)
    (next : r.next = C.label y) (pack : r.pack) (types : ∀ j ∈ ids, Compound.field (Compound.shapeAt f j))
    (sources : ids.mapM (liveAt s) = .ok vs) :
    Matches vars homes c m (.move r variant) y n
      ⟨true,(ids.foldl (fun row j => row.set! j none) s).set! i
        (some (.record (match r.tag with | none => vs | some k => .word k.toUInt64 :: vs))),m⟩ := by
  obtain ⟨xs,read,rfl⟩ := gather st known types (placed keys) sources
  let value := C.Views.Value.aggregate (make r.tag xs)
  refine ⟨c.set! i (some value),?_,?_,Effects.scalar _ _ (by simp [value]),rfl⟩
  · simp [C.Views.Compound.step,base,keys,pack,read,next,value]
  · apply (clearAll st ids).updated (index_bound (Option.filter_eq_some.mp base).1)
    cases h : r.tag <;> simpa [value,make,h,fieldValue] using Holds.aggregate (m := m) (xs := make r.tag xs)

omit [Named homes vars] in
private theorem spread (st : Storage vars.length m s c homes) (ids : List Nat) (xs : List C.Views.Field)
    (named : ∀ j ∈ ids, ∃ a, C.Views.field? vars a = some j) :
    Storage vars.length m ((ids.zip (xs.map fieldValue)).foldl (fun row (i,x) => row.set! i (some x)) s)
      (scatter c ids xs) homes ∧ Effects vars c (scatter c ids xs) m m := by
  induction ids generalizing s c xs with
  | nil => exact ⟨st,.refl⟩
  | cons i ids ih =>
    cases xs with
    | nil => exact ⟨st,.refl⟩
    | cons x xs =>
      obtain ⟨_,hit⟩ := named i (.head _)
      obtain ⟨next,e⟩ := ih (st.updated (index_bound (Option.filter_eq_some.mp hit).1) (paired x)) xs (fun j h => named j (.tail _ h))
      exact ⟨next,(assigned i x).trans e⟩

omit [Named homes vars] in
private theorem stored (st : Storage vars.length m s c homes) (read : liveAt s i = .ok (.record vs)) :
    ∃ xs, c[i]? = some (some (.aggregate xs)) ∧ vs = xs.map fieldValue := by
  obtain ⟨_,key,held⟩ := st.paired (Workers.live_cell read) (by intro _; simp)
  cases held
  exact ⟨_,key,rfl⟩

private theorem dropField (x : C.Views.Field) (m : Reference.Memory) :
    Reference.release (fieldValue x) m = m := by
  induction x using C.Views.Field.rec (motive_2 := fun xs =>
      Reference.release (.record (xs.map fieldValue)) m = m)
  case word => simp [fieldValue,Reference.release]
  case fields => simp_all [fieldValue]
  case nil => simp [Reference.release]
  case cons => simp_all [Reference.release]

private theorem released (h : Holds m v u_) : release v m = m := by
  cases h <;> simp [release]
  rename_i xs
  simpa [fieldValue,release] using dropField (.fields xs) m

private theorem drop (st : Storage vars.length m s c homes) (base : C.Views.aggregate? vars arg = some i)
    (ran : runOp policy s m (.drop i) = .ok e) :
    Matches vars homes c m (.clean key arg (C.label y)) y n e := by
  obtain ⟨v,read,same⟩ := Result.bind_ok ran
  obtain ⟨_,_,hold⟩ := st.has (Workers.live_cell read)
    (Named.named _ (C.Views.named_index (Option.filter_eq_some.mp base).1))
  cases Except.ok.inj same
  exact ⟨c,rfl,st.clear i,.refl,released hold⟩

private theorem isRecord (ks : List Nat) (read : readFields v (ks ++ [k]) = .ok x) :
    ∃ vs, v = .record vs := by
  cases ks <;> obtain ⟨_,head,_⟩ := Result.bind_ok read <;>
    cases v <;> first | contradiction | exact ⟨_,rfl⟩

private theorem readPath (ks : List Nat) (xs : List C.Views.Field)
    (read : readFields (.record (xs.map fieldValue)) (ks ++ [k]) = .ok v) :
    ∃ ys w, C.Views.Compound.descend xs ks = some ys ∧ ys[k]? = some w ∧ fieldValue w = v := by
  induction ks generalizing xs with
  | nil =>
    cases at_ : xs[k]? <;> simp [readFields,at_] at read
    exact ⟨_,_,rfl,at_,Except.ok.inj read⟩
  | cons i ks ih =>
    obtain ⟨v,head,tail⟩ := Result.bind_ok read
    cases at_ : xs[i]? <;> simp [at_] at head
    rename_i f
    cases Except.ok.inj head
    change readFields (fieldValue f) (ks ++ [k]) = .ok _ at tail
    obtain ⟨_,record_⟩ := isRecord ks tail
    cases f with
    | word a => simp [fieldValue] at record_
    | fields zs =>
      have rest := ih zs (by simpa [fieldValue] using tail)
      simpa [C.Views.Compound.descend,at_] using rest

omit [Named homes vars] in
private theorem project (st : Storage vars.length m s c homes)
    (base : C.Views.Compound.locate vars r.base [] = some (i,ks)) (keys : C.Views.Compound.keys vars r = some [d])
    (next : r.next = C.label y) (get : r.pack = false) (plain : r.tag = none)
    (ran : runOp policy s m (.scalar d (.project i ⟨false,r.first::ks.reverse⟩)) = .ok e) :
    Matches vars homes c m (.move r false) y n e := by
  obtain ⟨_,val,eq⟩ := Result.bind_ok ran
  obtain ⟨x,read,some_⟩ := Result.bind_ok val
  cases Except.ok.inj some_
  cases Except.ok.inj eq
  obtain ⟨v,root,field⟩ := Result.bind_ok read
  have live : liveAt s i = .ok v := by simpa [readRoot] using root
  change readFields v (r.first::ks.reverse).reverse = .ok x at field
  rw [List.reverse_cons,List.reverse_reverse] at field
  obtain ⟨vs,rfl⟩ := isRecord ks field
  obtain ⟨root_,hit,rfl⟩ := stored st live
  obtain ⟨xs,w,descended,at_,rfl⟩ := readPath ks root_ field
  obtain ⟨_,pos⟩ := placed keys d (.head _)
  refine ⟨_,?_,st.updated (index_bound (Option.filter_eq_some.mp pos).1) (paired w),assigned d w,rfl⟩
  have head : (xs.drop r.first).head? = some w := by simpa using at_
  have room : 1 ≤ xs.length-r.first := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
  cases tail : xs.drop r.first <;> simp [tail] at head
  simp [C.Views.Compound.step,C.Views.Compound.contents,base,keys,get,hit,descended,C.Views.Compound.take_,plain,next,tail,head,scatter,guard,room]

private theorem size {xs : List C.Views.Field} (current : ValuesAt p.records f.proc.decl s)
    (read : liveAt s i = .ok (.record (.word v :: xs.map fieldValue)))
    (where_ : Compound.payload (Compound.shapeAt f i) v.toNat start count) : count = xs.length := by
  have h := current _ _ read
  change FrameOccupancy.Composition.Shaped _ (Compound.shapeAt f i) _ at h
  generalize Compound.shapeAt f i = l at *
  cases l <;> try contradiction
  cases h with
  | choice active fields =>
    cases fields with
    | product len _ => simpa [active,len] using where_.1.symm

omit [Named homes vars] in
private theorem variant (st : Storage vars.length m s c homes) (read : variantAt s i false = .ok pair) :
    ∃ x xs, liveAt s i = .ok (.record (.word x :: xs.map fieldValue)) ∧
      c[i]? = some (some (.aggregate (.word x :: xs))) ∧ pair = (x.toNat,xs.map fieldValue) := by
  obtain ⟨v,found,rest⟩ := Result.bind_ok read
  cases v <;> try contradiction
  obtain ⟨xs,hit,rfl⟩ := stored st found
  cases xs with
  | nil => contradiction
  | cons v xs =>
    cases v <;> simp only [List.map_cons,fieldValue] at found rest
    case fields xs => contradiction
    rename_i x
    cases Except.ok.inj rest
    exact ⟨x,xs,found,hit,rfl⟩

omit [Named homes vars] in
private theorem take_ (st : Storage vars.length m s c homes) (known : ValuesAt p.records f.proc.decl s)
    (base : C.Views.aggregate? vars r.base = some i) (keys : C.Views.Compound.keys vars r = some ids)
    (next : r.next = C.label y) (get : r.pack = false)
    (arm : Compound.payload (Compound.shapeAt f i) tag r.first ids.length) (small : tag < 256)
    (test : (r.tag = some tag ∧ r.miss = some (C.label n)) ∨ (r.tag = none ∧ e.ok = true))
    (ran : runOp policy s m (.caseOf i tag ids false) = .ok e) :
    Matches vars homes c m (.move r true) y n e := by
  obtain ⟨pair,read,eq⟩ := Result.bind_ok ran
  obtain ⟨x,xs,found,hit,rfl⟩ := variant st read
  have got : C.Views.Compound.contents vars c r.base = some (.word x :: xs) := by
    simp [C.Views.Compound.contents,C.Views.Compound.locate_slot base,hit,C.Views.Compound.descend]
  by_cases accepted : x.toNat = tag
  · have eqTag : x = tag.toUInt64 := by rw [←accepted]; simp
    have len : ids.length = xs.length := size known found (accepted.symm ▸ arm)
    simp only [accepted,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at eq
    cases Except.ok.inj eq
    obtain ⟨after,eff⟩ := spread (st.clear i) ids xs (placed keys)
    refine ⟨_,?_,after,eff,rfl⟩
    rcases test with ⟨test,_⟩ | ⟨test,_⟩ <;>
      simp [C.Views.Compound.step,keys,get,got,C.Views.Compound.take_,test,next,eqTag,len,guard]
  · have diff : x ≠ tag.toUInt64 := by
      intro eq_; apply accepted
      rw [eq_,UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
    simp [accepted] at eq
    cases eq
    obtain ⟨tag_,miss⟩ := test.resolve_right (by simp)
    exact ⟨c,by simp [C.Views.Compound.step,keys,get,got,C.Views.Compound.take_,tag_,miss,diff],st,.refl,rfl⟩

private theorem agreement (st : Storage f.worker.vars.length m s c homes) [Named homes f.worker.vars]
    (known : ValuesAt p.records f.proc.decl s) (checked : Compound.test f pc y n op u)
    (fixed : ∀ i k ids, op = .caseOf i k ids false → Compound.fixed f pc → e.ok = true)
    (ran : runOp policy s m op = .ok e) :
    Matches f.worker.vars homes c m u y n e := by
  unfold Compound.test at checked
  split at checked
  · obtain ⟨⟨base,keys⟩,next,pack,tag,_,types⟩ := checked
    obtain ⟨vs,read,eq⟩ := Result.bind_ok ran
    cases Except.ok.inj eq
    simpa only [tag] using built (variant := false) (n := n) st known base keys next pack types read
  · obtain ⟨⟨base,keys⟩,next,pack,tag,_,types⟩ := checked
    obtain ⟨vs,read,eq⟩ := Result.bind_ok ran
    cases Except.ok.inj eq
    simpa only [tag] using built (variant := true) (n := n) st known base keys next pack types read
  · obtain ⟨⟨base,keys⟩,next,get,arm,small,test⟩ := checked
    exact take_ st known base keys next get arm small (test.imp_right (fun t => ⟨t.1,fixed _ _ _ rfl t.2⟩)) ran
  · obtain ⟨path,keys,next,get,plain⟩ := checked
    obtain ⟨⟨i,ks⟩,base,eq⟩ := Option.map_eq_some'.mp path
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact project st base keys next get plain ran
  · obtain ⟨dst,src,rfl,kind⟩ := checked
    obtain ⟨_,copy,done⟩ := Result.bind_ok ran
    obtain ⟨_,live,eq⟩ := Result.bind_ok copy
    cases eq
    cases done
    obtain ⟨v,hit,rfl⟩ := read st known src kind live
    exact ⟨_,by simp [C.Views.Compound.step,dst,C.Views.Compound.source,src,hit],
      st.updated (index_bound (Option.filter_eq_some.mp dst).1) (paired v),assigned _ v,rfl⟩
  · obtain ⟨dst,src,rfl,_⟩ := checked
    obtain ⟨_,tag,done⟩ := Result.bind_ok ran
    obtain ⟨_,live,eq⟩ := Result.bind_ok tag
    obtain ⟨x,xs,_,hit,rfl⟩ := variant st live
    cases eq
    cases done
    simp only [show x.toNat.toUInt64 = x from UInt64.ofNat_toNat]
    refine ⟨_,?_,st.updated (index_bound (Option.filter_eq_some.mp dst).1) .word,assigned _ (.word x),rfl⟩
    have plain (base) : C.Views.field? f.worker.vars (.field base "tag") = none := rfl
    simp [C.Views.Compound.step,dst,C.Views.Compound.source,plain,src,hit,C.Views.Field.cell]
  · obtain ⟨base,rfl⟩ := checked
    exact drop st base ran
  · contradiction

private theorem empty {s : Slots} {m : Memory} (ran : runOp policy s m (.caseOf i k [] false) = .ok e)
    (takes : e.ok = true) : e = ⟨true,s.set! i none,m⟩ := by
  obtain ⟨⟨a,vs⟩,_,eq⟩ := Result.bind_ok ran
  dsimp only at eq
  split at eq <;> cases eq <;> first | contradiction | rfl

private theorem category (ok : Compound.test f pc y n op u) :
    atom op ∨ FrameOccupancy.Composition.family op = .product := by
  unfold Compound.test at ok
  split at ok <;> first | contradiction | exact .inl rfl | exact .inr rfl

variable {unit : C.TranslationUnit} {rule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg rule} {f : Member p unit.definitions} {scope : Interleaving.Addresses}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
variable (stack : Stack im notes policy scope m f start ks ls)
variable {initial : Memory} {raw : C.Views.Block}
variable (edits : Interleaving.Confined scope initial m)

include typed in
theorem execute (site : f.proc.code[pc]? = some (.step op y n)) (fetch : f.worker.fetch loc = some raw)
    (same : C.Views.Control.target raw = .compound u)
    (form : Compound.forms p.records) (test : Compound.test f pc y n op u) :
    Ordinary cur stack edits := by
  have works : ∃ e, runOp policy s m op = .ok e ∧
      Typed.Active p root notes policy f.proc start (if e.ok then y else n) e.slots := by
    rcases category test with simple | product_
    · exact activeStep simple typed (dispatch im typed) cur.typed site
    · exact productStep form product_ typed (dispatch im typed) cur.typed site
  obtain ⟨e,ran,next⟩ := works
  apply continuing cur stack edits fetch same next (.op cur.history site ran) (.op site ran) (Library.advance_step site ran)
  have fixed : ∀ i k ids, op = .caseOf i k ids false → Compound.fixed f pc → e.ok = true := by
    rintro i k ids rfl known
    exact cur.trace.fixed site ran known
  obtain ⟨out,step_,stored,eff,mem⟩ := agreement cur.storage (seen cur.typed) test fixed ran
  simp only [Follows,display,representedBy,mem]
  exact ⟨out,by simp [C.Views.Block.eval,step_],stored,eff⟩

include typed in
theorem omitted (site : f.proc.code[pc]? = some (.step (.caseOf i k [] false) y n))
    (fetch : f.worker.fetch loc = some raw) (same : C.Views.Control.target raw = .jump (C.label y))
    (form : Compound.forms p.records) (ok : Compound.fixed f pc) :
    Ordinary cur stack edits := by
  obtain ⟨e,ran,next⟩ := productStep (m:=m) (op:=.caseOf i k [] false) form rfl typed (dispatch im typed) cur.typed site
  cases empty ran (cur.trace.fixed site ran ok)
  apply continuing cur stack edits fetch same next (.op cur.history site ran) (.op site ran) (Library.advance_step site ran)
  exact ⟨c,rfl,cur.storage.clear i,.refl⟩

end ViveProofs.Renderer.Views.Group.Payloads
