-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonOutput.Value
import ViveProofs.Libraries.Authored.Closed

/-! Render a closed contract using the public field names. Arithmetic
    terms operate on words. Ranges use a relative start and count;
    the result describes every public slot and release in order. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Display
open Reference.Library.Collection
open Reference.Library.Adapter (Payload Diagram)
abbrev Json := Vive.JsonOutput.Value

def form : Form → String
  | .buffer => "buffer" | .sparse => "sparse" | .slice => "slice" | .compact => "compact"
  | .owner => "owner" | .span => "span" | .bytes => "bytes"
  | .octetBuffer => "buffer<u8>" | .octetSlice => "slice<u8>"
def metric : Metric → String
  | .arg n => n | .length s => "len("++s.name++")" | .capacity s => "capacity("++s.name++")"
def bin : IR.Bin → String
  | .add => "+" | .sub => "-" | .mul => "*" | .band => "&" | .bor => "|" | .xor => "^"
  | .shl => "<<" | .shr => ">>" | .mulHi => "mulhi" | .order => "order"
  | op => reprStr op
def op : IR.Cmp → String | .eq => "==" | .lt => "<" | .le => "<="
def scalar : Scalar → String
  | .lit n => toString n | .var m => metric m
  | .bin f a b => "("++scalar a++" "++bin f++" "++scalar b++")"
  | .zeros end_ a => s!"{repr end_}Zeros({scalar a})"
  | .invoke .lowByte a _ => "low8("++scalar a++")"
  | .invoke .quotient a b => "("++scalar a++" / "++scalar b++")"
  | .invoke .remainder a b => "("++scalar a++" % "++scalar b++")"
  | .invoke (.word s) i _ => s.name++"["++scalar i++"]"
  | .invoke (.octets s layout) i j => s!"load{layout.bytes*8}{if layout.bigEndian then "be" else "le"}({s.name}, {scalar i}+{scalar j})"
  | .invoke (.byte s layout) i _ => s!"load{layout.bytes*8}{if layout.bigEndian then "be" else "le"}({s.name}, {scalar i})"
def kind : Reference.Library.Collection.Kind → String | .owner => "word owner" | .buffer => "buffer" | .sparse => "sparse"
def demand : Demand → String
  | .fresh k n => "new "++kind k++"("++scalar n++")"
  | .grow s n => "reserve("++s.name++", "++scalar n++")"
  | .shrink s n => "shrink("++s.name++", "++scalar n++")"
def edit : Mutation.Edit → String
  | .write => "write" | .occupy => "fillSlot" | .vacate => "takeSlot"
  | .shift => "moveSlot"
  | .push => "push" | .pop => "pop" | .replace => "replace" | .swap => "swap"
  | .openCursor => "openCursor" | .closeCursor => "closeCursor"
  | .next => "next" | .nextBack => "nextBack" | .refill => "keep" | .lastKept => "lastKept" | .sliceItem => "read"
def update (op : Mutation.Edit) (src : String) (i : Scalar) (v : String) :=
  let fields := match op with
    | .vacate | .openCursor | .sliceItem => [src,scalar i]
    | .push | .refill => [src,v]
    | .pop | .closeCursor | .next | .nextBack | .lastKept => [src]
    | _ => [src,scalar i,v]
  edit op ++ "(" ++ String.intercalate ", " fields ++ ")"
def region : Region → String
  | .source s => s.name
  | .range s a n => "window("++region s++", "++scalar a++", "++scalar n++")"
  | .row s a n pitch rows i =>
    "row("++region s++", "++String.intercalate ", " ([a,n,pitch,rows,i].map scalar)++")"
mutual
def item : Object → String
  | .arg name => "value("++name++")"
  | .source s => form s.kind++"("++s.name++")"
  | .item s i => s.name++"["++scalar i++"]"
  | .whole s => s.name++"[..]"
  | .region v => region v
  | .part s a n | .wordPart s a n => "window("++s.name++", "++scalar a++", "++scalar n++")"
  | .acquired d id => if d.creates=0 then demand d else demand d ++ s!" at owner(next+{id})"
  | .bits n => scalar n
  | .octet n => "u8("++scalar n++")"
  | .ref v => "&"++item v
  | .record fs => "record("++String.intercalate ", " (fields_ fs)++")"
  | .revised k src i v => (update k (item src) i (item v))++".table"
  | .removed k src i v => (update k (item src) i (item v))++".item"
def fields_ : Members → List String
  | .nil => [] | .cons v vs => item v :: fields_ vs
end
mutual
def token : Term → String
  | .word (.lit n) => toString n | .word (.ref n) => scalar n
  | .atom v => item v
  | .ref p => "&"++token p
  | .record fs => "record("++String.intercalate ", " (members fs)++")"
def members : Reference.Library.Adapter.Fields Scalar Object → List String
  | .nil => [] | .cons t ts => token t :: members ts
end

def field (w : FieldWrite) :=
  s!"write{w.layout.bytes*8}{if w.layout.bigEndian then "be" else "le"}({w.target.name}, {scalar w.offset}, {scalar w.word})"
def action : Action → String
  | .write w => field w
  | .drop x => "release("++token x++")"
  | .free s => "free("++s.name++")"
  | .request d status => demand d++(if status then " granted" else " refused")
def test : Question → String
  | .opens w => "fits("++region w++")"
  | .writable w => "fits(" ++ field w ++ ")"
  | .cmp f a b => scalar a++" "++op f++" "++scalar b
  | .field i l n => s!"field({scalar i}, {l.bytes}, {scalar n})"
  | .range s i n | .fits s i n => "inside("++s.name++", "++scalar i++", "++scalar n++")"
  | .has s i => "present("++s.name++", "++scalar i++")"
  | .empty s => "empty("++s.name++")"
  | .edit d => (update d.edit (item d.table) d.position (item d.incoming))++".ok"
  | .admit past d => "allowed("++demand d++(if past.isEmpty then ")" else ", after ["++String.intercalate ", " (past.map action)++"])")
def fields (xs : Fields) := Vive.JsonOutput.encode (xs.map (Option.map token))
def result : Tree Outcome → Json
  | .leaf r => Vive.JsonOutput.object [("ok",Vive.JsonOutput.encode r.ok),("out",fields r.fields),
      ("effects",Vive.JsonOutput.encode (r.trace.map action))]
  | .branch t a b => Vive.JsonOutput.object [("if",.string (test t)),("then",result a),("else",result b)]
def formula (c : Reference.Library.Collection.Contract) := Vive.JsonOutput.object
  [("args",fields c.input),("result",result c.result)]
end Display

end ViveProofs.Libraries.Authored
