-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Declarations.Catalog

/-! The package check accepts exactly when all copies of a registrar issue the same set of keys. -/
namespace ViveProofs.Packages.Registrations.Check
open Vive Vive.Core Vive.Compiler.Package

private instance : LawfulBEq Methods.Registrar where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b
    all_goals
      first
      | contradiction
      | rename_i x y
        have eq : x = y := eq_of_beq h
        subst y
        rfl
  rfl := by
    intro a
    cases a <;> rename_i x <;> exact LawfulBEq.rfl (a := x)

abbrev Supplier := MethodTable × List (String × String × String) × List Record
abbrev Key := String × Registration
abbrev Policies := Std.HashSet String
abbrev Index := Std.HashMap Methods.Registrar (List Key)

def owner (policies : Policies) (name : String) (r : Registration) : Methods.Registrar :=
  Core.Methods.registrar name (policies.contains name) (Registration.first? r)

def keys (row : ProcedureBindings) : List Registration :=
  row.targets.map (fun k => .exact k.1) ++
  row.receivers.map (fun k => .receiver k.1) ++
  row.families.map (fun k => .family k.1)

private def submit (p : Policies) (n : String) (k : Registration) (data : Index) : Result (ForInStep Index) :=
  let who := owner p n k
  .ok (.yield (data.insert who ((n,k) :: data.getD who [])))

private def row (p : Policies) (entry : String × ProcedureBindings) (data : Index) : Result (ForInStep Index) := do
  let result ← forIn (keys entry.2) data (submit p entry.1)
  return .yield result

private def collect (policies : Policies) (rows : MethodTable) : Result Index :=
  forIn rows {} (row policies)

def owners (g : Supplier) : List (Methods.Registrar × String) :=
  g.2.1.map (fun (n,file,_) => (.worker n,file)) ++
  g.2.2.map (fun r => (.nominal r.name,r.origin))

private def snapshot (data : Index) (who : Methods.Registrar) : List Key := data.getD who []

def sources (p : Policies) (n : String) (xs : List Registration) (key : Key) (o : Methods.Registrar) :=
  key.1 = n ∧ owner p n key.2 = o ∧ key.2 ∈ xs

/-- An operation may occur in several rows. A single matching row supplies the key. -/
def issuedBy (p : Policies) (methods : MethodTable) (key : Key) (o : Methods.Registrar) :=
  ∃ pair ∈ methods, sources p pair.1 (keys pair.2) key o

private theorem feed {xs : List Registration} (h : forIn xs initial (submit p n) = .ok out) (key : Key) (o : Methods.Registrar) :
    key ∈ out.getD o [] ↔ key ∈ initial.getD o [] ∨ sources p n xs key o := by
  induction xs generalizing initial with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    simp [sources]
  | cons k xs ih =>
    rw [List.forIn_cons] at h
    let who := owner p n k
    change forIn xs (initial.insert who ((n,k) :: initial.getD who [])) (submit p n) = .ok out at h
    rw [ih h,Std.HashMap.getD_insert]
    rcases key with ⟨m,t⟩
    simp only [sources,List.mem_cons]
    split <;> rename_i cond <;> simp only [beq_iff_eq,who] at cond
    all_goals by_cases same : t = k <;> simp [same,who,cond,or_comm,or_assoc]
    exact fun eq _ => Or.inl eq

private theorem supplied_cons (p : Policies) (pair : String × ProcedureBindings) (tail : MethodTable)
    (key : Key) (o : Methods.Registrar) :
    issuedBy p (pair::tail) key o ↔ sources p pair.1 (keys pair.2) key o ∨ issuedBy p tail key o := by
  simp [issuedBy,or_and_right,exists_or]

private theorem dispatched {methods : MethodTable} (h : forIn methods initial (row p) = .ok out) (key : Key) (o : Methods.Registrar) :
    key ∈ out.getD o [] ↔ key ∈ initial.getD o [] ∨ issuedBy p methods key o := by
  induction methods generalizing initial with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    simp [issuedBy]
  | cons pair tail ih =>
    rw [List.forIn_cons] at h
    obtain ⟨state,test,rest⟩ := Result.bind_ok h
    obtain ⟨next,done,returned⟩ := Result.bind_ok test
    cases returned
    rw [ih rest,feed done]
    rw [supplied_cons,or_assoc]

/-- Each index entry contains exactly the keys with this registrar. -/
private theorem lookup (h : collect p methods = .ok data) (k : Key) (o : Methods.Registrar) :
    k ∈ snapshot data o ↔ issuedBy p methods k o := by
  change forIn methods {} (row p) = .ok data at h
  have supplied := dispatched h k o
  simpa [snapshot] using supplied

/-- Compare only copies of the same declaring worker or receiver. -/
def Consistent (policies : Policies) (us : List Supplier) :=
  ∀ a ∈ us, ∀ b ∈ us, ∀ (o : Methods.Registrar) (f₁ f₂ : String),
    (o,f₁) ∈ owners a → (o,f₂) ∈ owners b →
      ∀ key, issuedBy policies a.1 key o ↔ issuedBy policies b.1 key o

private def put (suppliers : List Supplier) (data : Index) (claim : Methods.Registrar × String)
    (prior : Index) : Result (ForInStep Index) := do
  let (who,file) := claim
  let keys := data.getD who []
  if let some held := prior[who]? then
    if held == keys then return .yield prior
    if let some (name,_) := differentKey? held keys then
      let label := Surface.Driver.SelectionNames.spell {} name
      let label := if label != name then label else
        match suppliers.findSome? fun (_,ws,_) => ws.lookup name with
        | some (origin,source) => origin ++ "#" ++ source
        | none => name
      throw s!"conflicting registrations from '{file}' for '{label}'. Repack the dependencies with matching bindings."
  return .yield (prior.insert who keys)

private def stage (policies : Policies) (suppliers : List Supplier) (g : Supplier) (prior : Index) : Result (ForInStep Index) := do
  let data ← collect policies g.1
  let next ← forIn (owners g) prior (put suppliers data)
  return .yield next

/-- Unfold the compiler loops to expose their two indices. -/
private theorem equation (policies : List String) (inputs : List Supplier) :
    checkRegistrations policies inputs =
      (forIn inputs {} (stage (.ofList policies) inputs) >>= fun _ => .ok ()) := by
  rfl

private def agree (a b : List Key) := ∀ (x : Key), x ∈ a ↔ x ∈ b

/-- A later copy can replace the first list with a different order. -/
private def retains (a b : Index) := ∀ (o : Methods.Registrar) (old : List Key),
  a[o]? = some old → ∃ next, b[o]? = some next ∧ agree old next

private theorem reflexive (s : Index) : retains s s := fun _ v hit => ⟨v,hit,fun _ => Iff.rfl⟩

private def covers (p : Index) (data : Index) (o : Methods.Registrar) :=
  ∃ s, p[o]? = some s ∧ agree s (snapshot data o)

private theorem changed {prior : Index} (ok : ∀ old, prior[o]? = some old → agree old (snapshot data o)) :
    retains prior (prior.insert o (snapshot data o)) ∧ covers (prior.insert o (snapshot data o)) data o := by
  refine ⟨?_,snapshot data o,by simp,fun _ => Iff.rfl⟩
  intro n value hi
  by_cases same : n = o
  · subst n
    exact ⟨_,by simp,ok _ hi⟩
  exact ⟨value, by simp [Std.HashMap.getElem?_insert,Ne.symm same,hi],fun _ => Iff.rfl⟩

private theorem step (h : put suppliers data pair prior = .ok out) :
    ∃ p, out = .yield p ∧ retains prior p ∧ covers p data pair.1 := by
  obtain ⟨o,file⟩ := pair
  unfold put at h
  dsimp only at h
  cases mem : prior[o]? with
  | none =>
    rw [mem] at h
    cases h
    exact ⟨_,rfl,changed (by simp [mem])⟩
  | some value =>
    simp only [mem] at h
    by_cases same : (value == data.getD o []) = true
    · simp only [same,↓reduceIte] at h
      cases h
      refine ⟨prior,rfl,reflexive _,value,mem,?_⟩
      rw [eq_of_beq same]
      exact fun _ => Iff.rfl
    simp only [same,↓reduceIte] at h
    cases miss : differentKey? value (data.getD o []) with
    | some result =>
      obtain ⟨_,_⟩ := result
      rw [miss] at h
      contradiction
    | none =>
      rw [miss] at h
      cases h
      refine ⟨_,rfl,changed ?_⟩
      intro old hit
      cases Option.some.inj (mem.symm.trans hit)
      exact (Packages.Declarations.same_keys _ _).mp miss

private theorem retains_trans (h : retains p q) (k : retains q r) : retains p r := by
  intro o x reaches
  obtain ⟨y,my,xy⟩ := h o x reaches
  obtain ⟨z,mz,yz⟩ := k o y my
  exact ⟨z,mz,fun a => (xy a).trans (yz a)⟩

private theorem stable (h : retains p q) (k : covers p data owner_) : covers q data owner_ := by
  obtain ⟨old,m,e⟩ := k
  obtain ⟨now,m',same⟩ := h _ _ m
  exact ⟨now,m',fun a => (same a).symm.trans (e a)⟩

private theorem visit {xs : List α} (ok : Index → α → Prop)
    (carry : ∀ {s t item}, retains s t → ok s item → ok t item)
    {read : α → Index → Result (ForInStep Index)}
    (one : ∀ {s item out}, read item s = .ok out →
      ∃ t, out = .yield t ∧ retains s t ∧ ok t item)
    (done : forIn xs prior read = .ok last) :
    retains prior last ∧ ∀ item ∈ xs, ok last item := by
  induction xs generalizing prior with
  | nil =>
    cases done
    exact ⟨reflexive _,by simp⟩
  | cons item tail ih =>
    rw [List.forIn_cons] at done
    obtain ⟨_,ran,rest⟩ := Result.bind_ok done
    obtain ⟨next,rfl,left,hit⟩ := one ran
    obtain ⟨right,others⟩ := ih rest
    exact ⟨retains_trans left right,List.forall_mem_cons.mpr ⟨carry right hit,others⟩⟩

private def certifies (policies : Policies) (last : Index) (g : Supplier) :=
  ∃ data, collect policies g.1 = .ok data ∧ ∀ claim ∈ owners g, covers last data claim.1

private theorem complete (done : checkRegistrations policies inputs = .ok ()) :
    ∃ last, ∀ g ∈ inputs, certifies (.ofList policies) last g := by
  rw [equation] at done
  obtain ⟨last,loop,_⟩ := Result.bind_ok done
  refine ⟨last,(visit (certifies _) ?_ ?_ loop).2⟩
  · rintro _ _ _ keep ⟨d,run,covered⟩
    exact ⟨d,run,fun x mem => stable keep (covered x mem)⟩
  · intro s item out ran
    obtain ⟨data,rows,h⟩ := Result.bind_ok ran
    obtain ⟨next,checked,h⟩ := Result.bind_ok h
    cases h
    obtain ⟨more,written⟩ := visit (fun p (claim : Methods.Registrar × String) => covers p data claim.1)
      (fun keep hit => stable keep hit) (fun move => step move) checked
    exact ⟨next,rfl,more,data,rows,written⟩

private theorem matched (done : checkRegistrations policies inputs = .ok ())
    (m : a ∈ inputs) (n : b ∈ inputs) (ea : (o,fileA) ∈ owners a) (eb : (o,fileB) ∈ owners b) (key : Key) :
    issuedBy (.ofList policies) a.1 key o ↔ issuedBy (.ofList policies) b.1 key o := by
  obtain ⟨last,cert⟩ := complete done
  obtain ⟨da,ha,sa⟩ := cert a m
  obtain ⟨db,hb,sb⟩ := cert b n
  obtain ⟨left,x,ag⟩ := sa _ ea
  obtain ⟨right,y,bg⟩ := sb _ eb
  have eq : left = right := Option.some.inj (x.symm.trans y)
  subst right
  rw [← lookup ha,← lookup hb]
  exact (ag key).symm.trans (bg key)

private theorem total {α σ : Type} (xs : List α) (step : α → σ → Result (ForInStep σ)) (P : σ → Prop)
    {initial : σ} (start : P initial) (next : ∀ x ∈ xs, ∀ s, P s → ∃ t, step x s = .ok (.yield t) ∧ P t) :
    ∃ result : σ, forIn (m := Result) xs initial step = .ok result ∧ P result := by
  induction xs generalizing initial with
  | nil => exact ⟨initial,by rw [List.forIn_nil]; rfl,start⟩
  | cons x xs ih =>
    obtain ⟨v,e,ready⟩ := next x (by simp) _ start
    obtain ⟨last,ok,steady⟩ := ih ready (fun item mem => next item (List.mem_cons_of_mem x mem))
    refine ⟨last,?_,steady⟩
    rw [List.forIn_cons,e]
    exact ok

private theorem collect_ok (p : Policies) (methods : MethodTable) : ∃ result, collect p methods = .ok result := by
  change ∃ result, forIn methods {} (row p) = .ok result
  suffices ∃ result, forIn methods {} (row p) = .ok result ∧ True by
    obtain ⟨v,h,_⟩ := this; exact ⟨v,h⟩
  refine total _ _ (fun _ => True) trivial ?_
  intro entry _ store _
  obtain ⟨after,done,_⟩ := total (keys entry.2) (submit p entry.1) (fun _ => True)
    (initial := store) trivial (fun _ _ _ _ => ⟨_,rfl,trivial⟩)
  exact ⟨after, by unfold row; rw [done];rfl,trivial⟩

private def Ready (policies : Policies) (us : List Supplier) (s : Index) :=
  ∀ b ∈ us, ∀ (o : Methods.Registrar) (f : String) (held : List Key),
    (o,f) ∈ owners b → s[o]? = some held →
      ∀ key, key ∈ held ↔ issuedBy policies b.1 key o

private theorem advance (ready : Ready p us prior) (valid : Consistent p us)
    (m : g ∈ us) (dec : (who,loc) ∈ owners g) (generated : collect p g.1 = .ok data) :
    ∃ result, put suppliers data (who,loc) prior = .ok (.yield result) ∧ Ready p us result := by
  let mine := data.getD who []
  have add : Ready p us (prior.insert who mine) := by
    intro b mem o f held there lc
    rw [Std.HashMap.getElem?_insert] at lc
    split at lc
    · rename_i answer
      have e' : who = o := eq_of_beq answer
      subst o
      cases lc
      exact fun key => (lookup generated key who).trans (valid _ m _ mem who loc f dec there key)
    exact ready _ mem _ _ _ there lc
  cases e : prior[who]? with
  | none => exact ⟨prior.insert who mine,by simp only [put,e]; rfl,add⟩
  | some held =>
    have same : agree held mine :=
      fun k => (ready _ m _ _ _ dec e k).trans (lookup generated k who).symm
    have none_ : differentKey? held mine = none := (Packages.Declarations.same_keys _ _).mpr same
    by_cases equal : (held == data.getD who []) = true
    · exact ⟨prior,by simp only [put,e,equal,↓reduceIte]; rfl,ready⟩
    refine ⟨prior.insert who mine,?_,add⟩
    simp only [put,e,equal,↓reduceIte]
    unfold mine at none_
    rw [none_]
    rfl

private theorem sufficient (valid : Consistent (.ofList names) xs) :
    checkRegistrations names xs = .ok () := by
  let p : Policies := .ofList names
  have start : Ready p xs {} := by
    intro b m o f held dec h
    simp at h
  have next : ∀ g ∈ xs, ∀ s, Ready p xs s → ∃ t, stage p xs g s = .ok (.yield t) ∧ Ready p xs t := by
    intro g has s ok
    obtain ⟨data,done⟩ := collect_ok p g.1
    obtain ⟨last,issue,fits⟩ := total (owners g) (put xs data) (Ready p xs) ok
      (fun pair owner _ now => advance now valid has owner done)
    refine ⟨last,?_,fits⟩
    unfold stage
    rw [done]
    change (forIn (owners g) s (put xs data) >>= fun nxt => Except.ok (ForInStep.yield nxt)) = _
    rw [issue]
    rfl
  obtain ⟨last,h,_⟩ := total xs _ _ start next
  rw [equation,h]
  rfl

/-- No key may be present in only one supplied copy of its registrar. -/
theorem exactSets (names : List String) (xs : List Supplier) :
    checkRegistrations names xs = .ok () ↔ Consistent (.ofList names) xs :=
  ⟨fun hit _ a _ b _ _ _ ea eb key => matched hit a b ea eb key, sufficient⟩

/-- Reordering and repeating a supplier preserves acceptance. -/
theorem symmetric (names : List String) {xs ys : List Supplier}
    (reorder : ∀ g, g ∈ xs ↔ g ∈ ys) :
    checkRegistrations names xs = .ok () ↔ checkRegistrations names ys = .ok () := by
  simp only [exactSets,Consistent,reorder]

end ViveProofs.Packages.Registrations.Check
