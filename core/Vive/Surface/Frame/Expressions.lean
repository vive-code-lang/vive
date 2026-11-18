-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operations
import Vive.Surface.Frame.Host
import Vive.Surface.Bounds
import Vive.Core.ByteLayout
import Vive.Core.ByteLiterals

namespace Vive.Surface.Frame

private def mark (s : Site) (label : String) : Compile Unit := emit s [label ++ ":"]
private def jump (s : Site) (label : String) : Compile Unit := emit s ["jump",label]

/-- A byte literal describes a set over the 256 possible byte values. Each
    word holds the membership bits of one consecutive group of 64 values. -/
private def byteMasks (data : Array UInt8) : Array Nat := Id.run do
  let mut masks := #[]
  for byte in data do
    let n := byte.toNat
    while masks.size ≤ n/64 do masks := masks.push 0
    masks := masks.modify (n/64) (fun mask => mask ||| (1 <<< (n%64)))
  return masks

private def byteSetBit (site : Site) (x : String) (masks : Array Nat) : Compile String := do
  let mask ← if masks.size == 1 then pure (toString masks[0]!) else do
    let dst ← freshWord
    let ready ← freshLabel
    for i in [:masks.size-1] do
      let next ← freshLabel
      emit site ["lt",x,toString (64*(i+1)),"else",next]
      emit site ["set",dst,toString masks[i]!]
      jump site ready
      mark site next
    emit site ["set",dst,toString masks.back!]
    mark site ready
    pure dst
  let bit ← freshWord
  emit site ["shr",bit,mask,x]
  emit site ["and",bit,bit,"1"]
  return bit

private def compareMembers (site : Site) (x : String) (members : Array String) (hit : String) : Compile Unit := do
  for member in members do
    let next ← freshLabel
    emit site ["eq",x,member,"->",hit,next]
    mark site next

private def byteSet (site : Site) (x : String) (literal : Token) (yes : Option String) (refusal : List String) : Compile Unit := do
  let data ← liftM <| Core.ByteLiterals.decode literal.text
  let masks := byteMasks data
  -- If testing the members needs no more comparisons than locating a
  -- mask, use the same short-circuit chain as a list of word literals.
  if data.size ≤ masks.size then
    let hit ← match yes with | some label => pure label | none => freshLabel
    compareMembers site x (data.map toString) hit
    emit site (["lt","0","0"] ++ refusal)
    if yes.isNone then mark site hit
  else
    -- Core shifts wrap their count. Check the group before indexing its bits.
    emit site (["lt",x,toString (64*masks.size)] ++ refusal)
    let bit ← byteSetBit site x masks
    emit site (["lt","0",bit] ++ refusal)
    if let some label := yes then jump site label

private def resultPlace (dest : Option String) : Compile String :=
  match dest with
  | some name => pure name
  | none => freshWord

private def floatType? (place : String) : Compile (Option String) := do
  let some ty ← placeType place | return none
  return if ← isFloatType ty then some ty else none

private def floatResult (site : Site) (ty : String) (dest : Option String)
    (operation : String) (args : List String) : Compile String := do
  let out ← match dest with | some dst => pure dst | none => freshSlot ty
  emit site (operation :: out :: args)
  return out

private def isBoolean (dest : Option String) : Compile Bool := do
  return (← dest.mapM placeType).join == some "bool"

private def assignWord (s : Site) (dest : Option String) (value : String) : Compile String := do
  let some out := dest | return value
  let ty := (← placeType value).getD "word"
  let op ← if ty == "bool" && !(← isBoolean dest) then pure "bool-word"
    else if ty != "word" && ((← isFloatType ty) || ((← get).shapes.hostType? ty).isSome) then pure "dup"
    else pure "set"
  emit s [op,out,value]
  return out

private def assignBoolean (s : Site) (dest : Option String) (v : Bool) : Compile String := do
  if ← isBoolean dest then
    emit s ["bool-set",dest.get!,toString v]
    return dest.get!
  assignWord s dest (if v then "1" else "0")

/-- All comparison contexts share the same typed predicate, including guards
    with a single refusal edge and comparisons used as values. -/
private def predicateOperands (cmp : Comparison) (x y : String) : Compile (String × String × String) := do
  if (cmp.op matches .eq) && (← placeType x) == some "str" then return ("str-eq",x,y)
  return cmp.operands x y

private def choose (s : Site) (test : String → String → Compile Unit)
    (onTrue onFalse : Compile String) : Compile Unit := do
  let yes ← freshLabel
  let no ← freshLabel
  let done_ ← freshLabel
  test yes no
  mark s yes
  discard onTrue
  jump s done_
  mark s no
  discard onFalse
  mark s done_

private def selectValue (s : Site) (op dst x y a b : String) : Compile Unit := do
  if op == "str-eq" then
    choose s (fun yes no => emit s [op,x,y,"->",yes,no]) (assignWord s (some dst) a) (assignWord s (some dst) b)
  else emit s ["select." ++ op,dst,x,y,a,b]

private def arithmetic (t : Token) (x y : String) (dest : Option String := none) : Compile String := do
  let s := t.toSite
  if let some ty ← floatType? x then
    let operation ← match t.text with
      | "+" => pure "fp.add" | "-" => pure "fp.sub" | "*" => pure "fp.mul" | "/" => pure "fp.div"
      | _ => problem t "expected a floating arithmetic operator"
    return ← floatResult s ty dest operation [x,y]
  let op := if (← get).logical.any (·.arithmetic == .wrapping) &&
      ["+","-","*","<<",">>"].contains t.text then t.text ++ "%" else t.text
  -- Checked addition observes the sum before it can publish the assignment.
  let out ← resultPlace (if op == "+" then none else dest)
  if let some cmp := comparison? op then
    let (op,l,r) ← predicateOperands cmp x y
    selectValue s op out l r (if cmp.reversed then "0" else "1") (if cmp.reversed then "1" else "0")
    return out
  match op with
  | "+" | "+%" =>
    emit s ["add",out,x,y]
    if op == "+" then
      emit s ["le",x,out,"?"]
      return ← assignWord s dest out
  | "-" | "-%" =>
    if op == "-" then emit s ["le",y,x,"?"]
    emit s ["sub",out,x,y]
  | "*" | "*%" =>
    if op == "*" then
      let high ← freshWord
      emit s ["mulhi",high,x,y]
      emit s ["eq",high,"0","?"]
    emit s ["mul",out,x,y]
  | "/" | "%" =>
    let other ← freshWord
    let (q,r) := if op == "/" then (out,other) else (other,out)
    emit s ["divmod",q,r,x,y,"?"]
  | "<<%" | ">>%" => emit s [if op == "<<%" then "shl" else "shr",out,x,y]
  | "<<" | ">>" =>
    if let some count := y.toNat? then
      if count >= 64 then emit s ["le",y,"63","?"]
    else emit s ["le",y,"63","?"]
    if op == "<<" then
      let limit ← freshWord
      emit s ["shr",limit,toString wordMax,y]
      emit s ["le",x,limit,"?"]
    emit s [if op == "<<" then "shl" else "shr",out,x,y]
  | "&" => emit s ["and",out,x,y]
  | "^" => emit s ["xor",out,x,y]
  | "|" => emit s ["or",out,x,y]
  | _ => problem t "unknown word operator"
  return out

private def viewRoot (t : Token) : Compile (String × String) := do
  let root ← resolve t.text
  match ← placeType root with
    | some "span" => return (root,"span")
    | some "owner" => return (root,"owner")
    | some "ref<owner>" => return (root,"ref")
    | some "bytes" | some "mutbytes" => return (root,"bytes")
    | _ => problem t "expected a byte or word view"

/-- A dynamic endian selector lowers both cases to ordinary Core layouts.
    Index, value, and selector terms are each evaluated once. -/
private def endianAccess (site : Site) (width endian : String)
    (access : String → Compile Unit) : Compile Unit := do
  let little := width ++ "le"
  let big := width ++ "be"
  let .ok _ := Core.ByteLayout.parse little | problem (site.token width) "unknown packed layout"
  if let some value := endian.toNat? then return ← access (if value == 0 then little else big)
  let other ← freshLabel
  let done_ ← freshLabel
  emit site ["eq",endian,"0","else",other]
  access little
  jump site done_
  mark site other
  access big
  mark site done_

/-- Copy in source order and retain the written prefix on refusal. For
    static bytes, a full destination window admits packed constant stores.
    The short path shares the dynamic copy loop. -/
private def writeBytes (t : Token) (dst at_ src : String) (dest : Option String) : Compile String := do
  let s := t.toSite
  let out ← resultPlace dest
  let slow ← freshLabel
  let done_ ← freshLabel
  let length ← freshWord
  emit s ["bytes.len",length,dst]
  emit s ["le",at_,length,"?"]
  let count ← if src.startsWith "\"" then do
    let data ← liftM <| Core.ByteLiterals.decode src
    let window ← freshSlot "mutbytes"
    emit s ["bytes.window",window,dst,at_,toString data.size,"else",slow]
    let mut i := 0
    while i < data.size do
      let (width,layout) := if data.size-i ≥ 8 then (8,"u64le")
        else if data.size-i ≥ 4 then (4,"u32le") else if data.size-i ≥ 2 then (2,"u16le") else (1,"u8")
      let mut value := 0
      for j in [:width] do value := value + data[i+j]!.toNat * 256^j
      emit s ["bytes.write",window,toString i,layout,toString value,"?"]
      i := i+width
    emit s ["drop",window]
    emit s ["add",out,at_,toString data.size]
    jump s done_
    mark s slow
    pure (toString data.size)
    else do
      let len ← freshWord
      emit s ["bytes.len",len,src]
      pure len
  let head ← freshLabel
  let finish ← freshLabel
  let i ← freshWord
  let pos ← freshWord
  let byte ← freshWord
  emit s ["set",i,"0"]
  mark s head
  emit s ["lt",i,count,"else",finish]
  emit s ["add",pos,at_,i]
  emit s ["bytes.load",byte,src,i,"?"]
  emit s ["bytes.store",dst,pos,byte,"?"]
  emit s ["add",i,i,"1"]
  jump s head
  mark s finish
  emit s ["add",out,at_,count]
  mark s done_
  return out

private def placePath (e : Expr) : Option (Token × List String) := collect e []
where
  collect : Expr → List String → Option (Token × List String)
    | .name n, fields => some (n,fields)
    | .field base field, fields => collect base (field.text :: fields)
    | _, _ => none

private structure Place where
  root : String
  fields : List String

private def resolvePlace (t : Token) (arg : Expr) : Compile Place := do
  let some (base,fields) := placePath arg | problem t "expected an addressable place"
  match fields with
  | first :: rest =>
    if let some opened := (← get).projections[base.text ++ "." ++ first]? then
      return ⟨opened,rest⟩
  | [] => pure ()
  return ⟨← resolve base.text,fields⟩

private def Place.borrowType (place : Place) (t : Token) : Compile String := do
  let some ty ← placeType place.root | problem t "expected a typed place"
  let element ← if place.fields.isEmpty then pure ty else do
    let (kind,args) ← liftM <| Core.typeApplication ((ty.splitOn "@").head!)
    let record := if kind == "ref" then args.head! else ty
    place.fields.foldlM (init := record) fun record field => do
      let fs ← liftM <| (← get).shapes.fields record
      let some child := fs.lookup field | problem t s!"unknown field '{field}'"
      pure child
  return "ref<" ++ element ++ ">"

def bindingType (e : Expr) : Compile String := do
  if let some ty ← hostType? e then return ty
  if let .unary op arg := e then
    if op.text == "&" then return ← (← resolvePlace op arg).borrowType op
  return "word"

/-- A declared destination supplies the result type even when the record's
    definition lives in another module. Core checks access and loan origin. -/
private def borrowValue (t : Token) (arg : Expr) (dest : Option String) : Compile String := do
  let p ← resolvePlace t arg
  let out ← match dest with
    | some dst => pure dst
    | none => freshSlot (← p.borrowType t)
  if p.fields.isEmpty then emit t.toSite ["ref.local",out,p.root]
  else emit t.toSite (["borrow place",out,p.root] ++ p.fields)
  return out

mutual
  /-- Keep typed carriers when projecting or forwarding an argument. Convert a
      bool at the use that needs its zero-or-one word representation. -/
  private partial def word (e : Expr) (dest : Option String := none) : Compile String := do
    let result ← value e dest
    if dest.isSome || (← placeType result) != some "bool" then return result
    let dst ← freshWord
    emit e.site ["bool-word",dst,result]
    return dst

  private partial def materialize (e : Expr) (dest : Option String) : Compile String := do
    let dst ← resultPlace dest
    choose e.site (branch e) (assignBoolean e.site (some dst) true) (assignBoolean e.site (some dst) false)
    return dst

  private partial def value (e : Expr) (dest : Option String := none) : Compile String := do
    if e matches .field .. | .index .. then
      if let some path ← hostPath? e then
        let out ← readHost (word ·) path dest
        if dest == some out then return out
        return ← assignWord e.site dest out
    match e with
    | .propagate _ arg => value arg dest
    | .literal s n =>
      if n > wordMax then problem (s.token "") "integer does not fit in a word"
      assignWord s dest (toString n)
    | .boolean s b => assignBoolean s dest b
    | .name t => assignWord t.toSite dest (← resolve t.text)
    | .unary op arg =>
      if op.text == "&" then return ← borrowValue op arg dest
      if op.text == "!" && (← isBoolean dest) then return ← materialize e dest
      let x ← word arg
      match op.text with
      | "!" =>
        let r ← resultPlace dest
        emit op.toSite ["select.eq",r,x,"0","1","0"]
        return r
      | "-" =>
        if let some ty ← floatType? x then return ← floatResult op.toSite ty dest "fp.neg" [x]
        return ← arithmetic op "0" x dest
      | _ => problem op "unknown unary word operator"
    | .binary op lhs rhs =>
      if op.text == "&&" || op.text == "||" then return ← materialize e dest
      if ← isBoolean dest then
        if (comparison? op.text).isSome then return ← materialize e dest
        if op.text == "^" then
          let x ← input lhs (some "bool")
          let y ← input rhs (some "bool")
          emit op.toSite ["bool-xor",dest.get!,x,y]
          return dest.get!
      arithmetic op (← word lhs) (← word rhs) dest
    | .field base field => do
      let place ← resolvePlace field base
      if field.text == "bits" && place.fields.isEmpty && (← floatType? place.root).isSome then
        let r ← resultPlace dest
        emit field.toSite ["fp.bits",r,place.root]
        return r
      if let .name name := base then
        if let some opened := (← get).projections[name.text ++ "." ++ field.text]? then
          return ← assignWord field.toSite dest opened
      let r ← resultPlace dest
      if place.fields.isEmpty || !["len","capacity"].contains field.text then
        emit field.toSite (["read place",r,place.root] ++ place.fields ++ [field.text])
      else
        let view ← freshSlot (← place.borrowType field)
        emit field.toSite (["borrow place",view,place.root] ++ place.fields)
        emit field.toSite ["read place",r,view,field.text]
        emit field.toSite ["drop",view]
      return r
    | .index base s idx =>
      let r ← resultPlace dest
      match base with
      | .name t =>
        if (← placeType t.text).isNone && (← get).tables.contains t.text then
          let index ← word idx
          -- An out-of-range lookup preserves the index. Other destinations publish on success.
          if index == r then emit s ["call",t.text,r,"?"]
          else emit s ["call",t.text,index,"=>",r,"?"]
        else
          let (root,carrier) ← viewRoot t
          emit s [carrier ++ ".load",r,root,← word idx,"?"]
      | .field (.name t) format =>
        let (root,carrier) ← viewRoot t
        unless carrier == "bytes" do problem format "packed layouts require a byte view"
        let .ok _ := Core.ByteLayout.parse format.text | problem format "unknown byte layout"
        emit s ["bytes.read",r,root,← word idx,format.text,"?"]
      | .call t #[order] =>
        let [name,width] := t.text.splitOn "." | problem t "expected view.layout(endian)"
        let (root,carrier) ← viewRoot {t with text := name}
        unless carrier == "bytes" do problem t "packed layouts require a byte view"
        let endian ← word order
        let index ← word idx
        endianAccess s width endian fun fmt => emit s ["bytes.read",r,root,index,fmt,"?"]
      | _ => problem (s.token "[") "expected a named view"
      return r
    | .call t args =>
      if t.text == "if word" then
        let #[test,yes,no] := args | problem t "expected two conditional values"
        let result ← resultPlace dest
        if let .literal _ _ := yes then
          if let .literal _ _ := no then
            let (op,left,right,reversed) ← match test with
              | .binary comparison a b => do
                if let some cmp := comparison? comparison.text then
                  let (op,left,right) ← predicateOperands cmp (← word a) (← word b)
                  pure (op,left,right,cmp.reversed)
                else pure ("eq",← word test,"0",true)
              | _ => pure ("eq",← word test,"0",true)
            let a ← word yes
            let b ← word no
            selectValue t.toSite op result left right (if reversed then b else a) (if reversed then a else b)
            return result
        choose t.toSite (branch test) (value yes (some result)) (value no (some result))
        return result
      if ["in []","in ..","in bytes"].contains t.text then
        return ← materialize e dest
      if (← get).logical.isSome then
        if let [receiver,method] := t.text.splitOn "." then
          let root ← resolve receiver
          if let some ty ← placeType root then
            if ty == "mutbytes" && method == "write" then
              let #[offset,source] := args | problem t "write expects an offset and a byte view"
              return ← writeBytes t root (← word offset) (← word source) dest
            let (carrier,params) ← liftM <| Core.typeApplication ty
            let target := carrier ++ "_" ++ method
            if (← get).calls.contains target then
              let callee := if params.isEmpty then target else target ++ "<" ++ String.intercalate "," params ++ ">"
              return ← value (.call {t with text := callee} (#[.name {t with text := receiver}] ++ args)) dest
      let t := {t with text := ← callTarget t.text}
      if (← get).logical.isSome && ["min","max","clz","ctz","sext","sar","mulhi"].contains t.text && !(← get).calls.contains t.text then
        let operands ← args.mapM fun arg => word arg
        let r ← resultPlace dest
        if ["min","max"].contains t.text then
          let #[x,y] := operands | problem t "min and max take two words"
          let (yes,no) := if t.text == "min" then (x,y) else (y,x)
          emit t.toSite ["select.lt",r,x,y,yes,no]
        else emit t.toSite (t.text :: r :: operands.toList)
        return r
      if t.text == "Word" || (t.text == "word" && (← get).logical.isSome) then
        let #[a] := args | problem t "Word expects one operand"
        return ← word a dest
      if let some callee ← lookupCall t then
        let payload := match dest with | some n => [n] | none => []
        let results ← callResults t args callee payload
        match results.toList with
        | [] =>
          if dest.isSome then problem t "call has no fresh result"
          return ""
        | [result] =>
          let ty := (← placeType result).getD "word"
          if some result == dest then return result
          if ty != "word" then
            if let some dst := dest then
              if ty == "bool" && (← placeType dst) == some "word" then
                emit t.toSite ["bool-word",dst,result]
                emit t.toSite ["clear",result]
                return dst
              emit t.toSite ["move",result,dst]
              return dst
            return result
          let r ← resultPlace dest
          emit t.toSite ["set",r,result]
          emit t.toSite ["clear",result]
          return r
        | _ => problem t "bind the result places together"
      let mut inputs := #[]
      for a in args do
        let x ← word a
        if let some ty ← placeType x then
          if ["bytes","mutbytes","span"].contains ty then
            inputs := inputs.push x
            continue
          if !ty.isEmpty && ty != "word" then problem t "pass non-word places with an explicit call"
        let snapshot ← freshWord
        emit a.site ["set",snapshot,x]
        inputs := inputs.push snapshot
      let out ← freshWord
      let r ← resultPlace dest
      emit t.toSite (["call",t.text] ++ inputs.toList ++ [out,"?"])
      emit t.toSite ["set",r,out]
      -- A fresh result position must be vacant again on the next loop iteration.
      emit t.toSite ["clear",out]
      return r
    | _ => problem (e.site.token "") "expected a word expression or an explicit place operation"

  private partial def input (e : Expr) (ty : Option String) : Compile String := do
    if ty == some "word" then return ← word e
    if ty == some "bool" && !(e matches .name _) then return ← value e (some (← freshSlot "bool"))
    value e

  partial def callResults (t : Token) (args : Array Expr) (callee : Callable) (refusal : List String := []) : Compile (Array String) := do
    let t := {t with text := ← callTarget t.text}
    let formals := callee.frame.formals
    let inputs := formals.filter (·.live)
    let forwarded := fun (arg : Expr) => match arg with
      | .name n => n.text == ".."
      | _ => false
    let args ← if args.any forwarded then do
      let some edits := callee.edits | problem t "forwarded expression inputs require a logical signature"
      let fields := inputs.map fun f =>
        let n := Expr.name (t.toSite.token f.name)
        if callee.consumed.contains f.name then Expr.unary (t.toSite.token "move") n
        else if edits.contains f.name then Expr.unary (t.toSite.token "edit") n
        else n
      let expanded ← forwardPlaces t args.toList fields (fun a => if forwarded a then ".." else "")
      pure expanded.toArray
    else pure args
    unless inputs.length == args.size do problem t s!"{t.text} expects {inputs.length} inputs"
    let mut actuals := #[]
    let mut i := 0
    let mut fresh := #[]
    let mut names : Std.HashMap String String := {}
    -- A result may borrow a later input, so evaluate all supplied actuals
    -- before allocating vacant result storage and substituting loan origins.
    for f in inputs do
      let a := args[i]!
      let (arg,mode) := match a with
        | .unary op e => if ["edit","move","&"].contains op.text then (e,op.text) else (a,"")
        | _ => (a,"")
      if let some edits := callee.edits then
        let borrowing := mode == "&" && f.type.any (·.startsWith "ref<")
        unless borrowing || (mode == "edit") == edits.contains f.name do problem t s!"wrong edit mode for {f.name}"
        unless (mode == "move") == callee.consumed.contains f.name do problem t s!"wrong take mode for {f.name}"
      let v ← if mode == "" then input arg f.type else do
        let some (n,fields) := placePath arg | problem t "expected an addressable place"
        let c ← get
        if mode != "&" && c.logical.any (fun l => l.readOnly.contains n.text) then problem n "read-only input passed by edit"
        if mode == "&" && fields.isEmpty then
          let tmp ← freshSlot (f.type.getD "")
          borrowValue n arg (some tmp)
        else
          let path := String.intercalate "." (n.text :: fields)
          pure (c.projections[path]?.getD (String.intercalate "." ((← resolve n.text) :: fields)))
      let value ← if callee.edits.isNone && mode.isEmpty && !f.byValue && f.type == some "word" then do
        let tmp ← freshWord
        emit arg.site ["set",tmp,v]
        pure tmp
        else pure v
      names := names.insert f.name value
      i := i+1
    let success := callee.successResults
    let positions := Std.HashMap.ofList (success.zipIdx.map fun (f,i) => (f.name,i))
    for f in formals do
      if f.live then actuals := actuals.push (names.get! f.name)
      else
        let ty := callPlaceType (f.type.getD "word") fun n => names.getD n n
        let dst := positions[f.name]?.bind fun idx => refusal[idx]?
        let borrowed := ty.startsWith "ref<" || ty.startsWith "slice<" || ["bytes","mutbytes","span"].contains ty
        let tmp ← if borrowed && dst.isSome then pure dst.get! else freshSlot ty
        names := names.insert f.name tmp
        fresh := fresh.push (f,tmp)
        actuals := actuals.push tmp
    let failure := Std.HashSet.ofList ((callee.freshOn callee.frame.err).map (·.name))
    let results := success.toArray.map fun f => names.get! f.name
    let refused := fresh.filter fun (f,_) => failure.contains f.name
    if refused.isEmpty then emit t.toSite (["call",t.text] ++ actuals.toList ++ ["?"])
    else
      let ok ← freshLabel
      let err ← freshLabel
      emit t.toSite (["call",t.text] ++ actuals.toList ++ ["->",ok,err])
      mark t.toSite err
      for (f,tmp) in refused do
        if let some dst := positions[f.name]?.bind (fun i => refusal[i]?) then
          if dst == tmp then continue
          emit t.toSite (if f.type == some "word" then ["set",dst,tmp] else ["move",tmp,dst])
        else emit t.toSite ["drop",tmp]
      emitFailure t.toSite
      mark t.toSite ok
    -- A taken input returned on success still occupies the caller's original
    -- place. Stage it before tuple assignments can overwrite another result.
    let mut published := results
    for (f,pos) in success.zipIdx do
      if f.live then
        let dst ← freshSlot ((← placeType results[pos]!).getD (f.type.getD "word"))
        emit t.toSite ["move",results[pos]!,dst]
        published := published.set! pos dst
    return published

  private partial def branch (e : Expr) (yes no : String) : Compile Unit := do
    match e with
    | .call t args =>
      if t.text == "in bytes" then
        let #[subject,.name literal] := args | problem t "expected a byte literal"
        return ← byteSet t.toSite (← word subject) literal (some yes) ["else",no]
      if t.text == "in []" then
        let x ← word args[0]!
        compareMembers t.toSite x (← (args.extract 1 args.size).mapM fun member => word member) yes
        return ← jump t.toSite no
      if t.text == "in .." then
        let x ← freshWord
        discard <| word args[0]! (some x)
        let low ← freshWord
        discard <| word args[1]! (some low)
        let high ← word args[2]!
        emit t.toSite ["le",low,x,"else",no]
        return ← emit t.toSite ["lt",x,high,"->",yes,no]
    | .unary t arg =>
      if t.text == "!" then return ← branch arg no yes
    | .binary t lhs rhs =>
      if t.text == "&&" || t.text == "||" then
        let right ← freshLabel
        if t.text == "&&" then branch lhs right no else branch lhs yes right
        mark t.toSite right
        return ← branch rhs yes no
      if let some cmp := comparison? t.text then
        let (op,x,y) ← predicateOperands cmp (← word lhs) (← word rhs)
        emit t.toSite [op,x,y,"->",if cmp.reversed then no else yes,if cmp.reversed then yes else no]
        return
    | _ => pure ()
    let x ← word e
    emit e.site ["eq",x,"0","->",no,yes]
end

def expressionValue (e : Expr) := value e

def expressionTo (dest : String) (e : Expr) : Compile Unit := do
  discard <| word e (some dest)

def operand : Compile String := do word (← syntaxP Vive.Surface.expression)

def expressionInto (dest : String) : Compile Unit := do
  discard <| word (← syntaxP Vive.Surface.expression) (some dest)

/-- Read or write consecutive byte fields. The starting offset is evaluated
    once. Each individual access can refuse after the preceding fields became
    visible. An edited cursor advances after each successful field, whose
    complete extent is already known to fit the view. -/
def fieldSequence : Compile Unit := do
  let action ← take
  let reading := action.text == "read"
  let base ← name
  let (root,carrier) ← viewRoot base
  unless carrier == "bytes" do problem base "expected a byte view"
  expect "["
  let e ← syntaxP Surface.expression
  expect "]"
  let cursor ← match e with
    | .unary op arg => do
      if op.text != "edit" then pure none else
        let .name n := arg | problem op "an advancing offset must be a word place"
        if (← get).logical.any (·.readOnly.contains n.text) then
          problem n "advancing an input offset requires an edit parameter"
        let place ← resolve n.text
        unless (← placeType place) == some "word" do problem n "expected a word offset"
        pure (some place)
    | _ => pure none
  let start ← match cursor, e with
    | some place, _ => pure place
    | _, .literal .. => expressionValue e
    | _, _ => do
      let slot ← freshWord
      expressionTo slot e
      pure slot
  let mut offset := 0
  repeat
    let layout ← name
    let some format := (Core.ByteLayout.parse layout.text).toOption | problem layout "unknown packed layout"
    expect "("
    repeat
      let index ← if offset == 0 then pure start else
        if let some n := start.toNat? then pure (toString (min (n+offset) wordMax))
        else do
          let i ← freshWord
          emit layout.toSite ["add",i,start,toString offset]
          pure i
      if reading then
        let field ← name
        if (← get).logical.any (fun l => l.readOnly.contains field.text) then
          problem field "assignment requires an edit parameter"
        let n ← resolve field.text
        let n ← if (← get).types.contains n then pure n else declare field "word"
        if cursor == some n then problem field "the cursor and field destination must be distinct"
        emit field.toSite ["bytes.read",n,root,index,layout.text,"?"]
      else
        let v ← operand
        emit layout.toSite ["bytes.write",root,index,layout.text,v,"?"]
      if cursor.isSome then emit layout.toSite ["add",start,start,toString format.bytes]
      else offset := offset + format.bytes
      if ← accept ")" then break
      expect ","
    if ← accept ";" then break

/-- Indexed writes use the same bounds/refusal edge as reads. Core owns
    mutability and carrier checking for the selected byte layout. -/
def store : Compile Unit := do
  let t ← name
  let (root,carrier) ← viewRoot t
  let layout ← if ← accept "." then some <$> name else pure none
  let endian ← if layout.isSome && (← accept "(") then do
    let order ← operand
    expect ")"
    pure (some order)
    else pure none
  expect "["
  let idx ← operand
  expect "]"; discard <| accept "?"; expect "="
  let v ← operand
  expect ";"
  match layout with
  | some fmt =>
    unless carrier == "bytes" do problem fmt "packed layouts require a byte view"
    let access := fun (layout : String) => emit t.toSite ["bytes.write",root,idx,layout,v,"?"]
    if let some order := endian then endianAccess fmt.toSite fmt.text order access
    else
      let .ok _ := Core.ByteLayout.parse fmt.text | problem fmt "unknown byte layout"
      access fmt.text
  | none =>
    unless carrier == "owner" || carrier == "bytes" do problem t "indexed writes require a mutable owner or byte view"
    emit t.toSite [carrier ++ ".store",root,idx,v,"?"]

def condition (yes no : String) : Compile Unit := do
  if (← get).logical.isSome && (← peek).text == "try" && Identifier.valid (← peekAt 1).text then
    discard take
    let (site,words) ← operationHead
    emit site (words ++ ["->",yes,no])
  else branch (← syntaxP Vive.Surface.expression) yes no

private def guardPredicate (e : Expr) (refusal : List String) : Compile Unit := do
  let (predicate,negated) := match e with
    | .unary op inner => if op.text == "!" then (inner,true) else (e,false)
    | _ => (e,false)
  if let .call t args := predicate then
    if !negated && t.text == "in bytes" then
      let #[subject,.name literal] := args | problem t "expected a byte literal"
      return ← byteSet t.toSite (← word subject) literal none refusal
    if !negated && t.text == "in .." then
      -- Bounds can themselves call a procedure that edits a previous operand.
      -- With literal endpoints the subject needs only one evaluation.
      if let .literal low lo := args[1]! then
        if let .literal high hi := args[2]! then
          let x ← word args[0]!
          if lo > wordMax then problem (low.token "") "integer does not fit in a word"
          if hi > wordMax then problem (high.token "") "integer does not fit in a word"
          if hi ≤ lo then return ← emit t.toSite (["lt","0","0"] ++ refusal)
          if lo != 0 then emit t.toSite (["lt",toString (lo-1),x] ++ refusal)
          return ← emit t.toSite (["le",x,toString (hi-1)] ++ refusal)
    if t.text == "in []" && args.size > 1 then
      if negated then
        if let ["else",target] := refusal then
          let subject ← word args[0]!
          compareMembers t.toSite subject (← (args.extract 1 args.size).mapM expressionValue) target
          return
      else
        let subject ← word args[0]!
        let matched ← freshLabel
        compareMembers t.toSite subject (← (args.extract 1 (args.size-1)).mapM expressionValue) matched
        emit t.toSite (["eq",subject,← word args.back!] ++ refusal)
        return ← mark t.toSite matched
  if let .binary t lhs rhs := predicate then
    if let some cmp := comparison? t.text then
      let (op,x,y) ← predicateOperands cmp (← word lhs) (← word rhs)
      if cmp.reversed == negated then return ← emit t.toSite ([op,x,y] ++ refusal)
      if op == "lt" then return ← emit t.toSite (["le",y,x] ++ refusal)
      if op == "le" then return ← emit t.toSite (["lt",y,x] ++ refusal)
      let next ← freshLabel
      let reject ← match refusal with
        | ["else",label] => pure (some label)
        | _ => pure none
      if let some label := reject then emit t.toSite [op,x,y,"->",label,next]
      else
        let label ← freshLabel
        emit t.toSite [op,x,y,"->",label,next]
        mark t.toSite label; emitFailure t.toSite
      mark t.toSite next
      return
  emit e.site (["lt","0",(← word e)] ++ refusal)

/-- Evaluate each predicate in order and stop at the first rejected guard. -/
def guardEdges : Compile Unit := do
  expect "guard"
  let first ← syntaxP Surface.expression
  let mut conditions := #[first]
  while ← accept "," do conditions := conditions.push (← syntaxP Surface.expression)
  if ← accept "->" then
    let yes ← name
    expect ","
    let no ← name
    expect ";"
    for e in conditions.pop do guardPredicate e ["else",no.text]
    return ← branch conditions.back! yes.text no.text
  let refusal ← if ← accept "else" then pure ["else",(← name).text] else do
    let st ← get
    if let some (target,depth) := st.recoveryLabel then
      if depth == st.opened.length then pure ["else",target] else pure ["?"]
    else pure ["?"]
  expect ";"
  for e in conditions do guardPredicate e refusal

def fallsThrough : Compile Bool := do
  let some line := (← get).lines.back? | return true
  return match line.words.head? with
    | some "return" | some "jump" | some "fault" | some "tail" => false
    | _ => true

/-- Parse a structured control statement. The supplied block reader owns lexical
    scope and can mix place operations and nested word control. -/
partial def structured? (block : Compile Unit) : Compile Bool := do
  let tok ← peek
  let s := tok.toSite
  match tok.text with
  | "if" =>
    discard take
    let yes ← freshLabel
    let no ← freshLabel
    condition yes no
    mark s yes; block
    if ← accept "else" then
      let fall ← fallsThrough
      let done_ ← freshLabel
      if fall then jump s done_
      mark s no
      if (← peek).text == "if" then discard <| structured? block else block
      if fall then mark s done_
    else mark s no
  | "repeat" =>
    if !(← get).logical.isSome then return false
    discard take
    let body ← freshLabel
    let test ← freshLabel
    let stop ← freshLabel
    let count ← if (← peek).text == "{" then pure none else do
      let left ← freshWord
      expressionInto left
      emit s ["lt","0",left,"else",stop]
      pure (some left)
    mark s body
    let outer := (← get).loopTargets
    modify fun st => {st with loopTargets := (stop,test)::outer}
    block
    modify fun st => {st with loopTargets := outer}
    mark s test
    if let some left := count then
      emit s ["sub",left,left,"1"]
      emit s ["eq",left,"0","->",stop,body]
    else
      expect "until"
      condition stop body
      expect ";"
    mark s stop
  | "while" =>
    discard take
    let test ← freshLabel
    let body ← freshLabel
    let stop ← freshLabel
    mark s test; condition body stop; mark s body
    let outer := (← get).loopTargets
    modify fun state => {state with loopTargets := (stop,test)::outer}
    block
    modify fun state => {state with loopTargets := outer}
    if ← fallsThrough then jump s test
    mark s stop
  | "for" =>
    discard take
    let index ← name
    expect "in"
    let source ← syntaxP Surface.expression
    if let some (table,rowIndex) := (match source with
        | .index (.field (.name t) field) _ row => if field.text == "rows" then some (t,row) else none
        | _ => none) then
      if (← placeType table.text).isSome then problem table "expected an immutable table"
      let some (some offsets) := (← get).tables[table.text]? | problem table "row iteration requires a table with offsets"
      let row ← expressionValue rowIndex
      let i ← freshWord
      let end_ ← freshWord
      emit s ["set",i,row]; emit s ["call",offsets,i,"?"]
      emit s ["add",end_,row,"1"]; emit s ["call",offsets,end_,"?"]
      withScope do
        let value ← declare index "word"
        let head ← freshLabel
        let stop ← freshLabel
        let advance ← freshLabel
        mark s head; emit s ["lt",i,end_,"else",stop]
        emit s ["set",value,i]; emit s ["call",table.text,value,"?"]
        let outer := (← get).loopTargets
        modify fun st => {st with loopTargets := (stop,advance)::outer}
        block
        modify fun st => {st with loopTargets := outer}
        mark s advance; emit s ["add",i,i,"1"]; jump s head; mark s stop
      return true
    let lower ← expressionValue source
    let indexed ← accept ".."
    let upper ← freshWord
    let span ← if indexed then do expressionInto upper; pure false else do
      let ty ← placeType lower
      unless ty == some "bytes" || ty == some "mutbytes" || ty == some "span" do
        problem index "expected a byte or word view"
      emit s [if ty == some "span" then "span.len" else "bytes.len",upper,lower]
      pure (ty == some "span")
    withScope do
      let visible ← declare index "word"
      let i ← freshWord
      let test ← freshLabel
      let body ← freshLabel
      let advance ← freshLabel
      let stop ← freshLabel
      emit s ["set",i,if indexed then lower else "0"]
      mark s test; emit s ["lt",i,upper,"->",body,stop]
      mark s body
      if indexed then emit s ["set",visible,i]
      else emit s [if span then "span.load" else "bytes.load",visible,lower,i,"?"]
      let outer := (← get).loopTargets
      modify fun state => {state with loopTargets := (stop,advance)::outer}
      block
      modify fun state => {state with loopTargets := outer}
      mark s advance; emit s ["add",i,i,"1"]; jump s test
      mark s stop
  | "break" | "continue" =>
    discard take
    let (stop,test)::_ := (← get).loopTargets | problem tok "loop transfer outside a loop"
    expect ";"
    jump s (if tok.text == "break" then stop else test)
  | _ => return false
  return true

end Vive.Surface.Frame
