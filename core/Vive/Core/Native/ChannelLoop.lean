-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.LaneAccess
import Vive.Core.Optimize.Loops.Channels

namespace Vive.Core.Native.ChannelLoop

open Loops.Lanes (Term Value Test)
open Loops.Channels (Plan)

private def word (e : Emitter) (p : Plan) : Value → String
  | .term k => s!"t{k}"
  | .literal n => "((vec){0} + (lane_t)UINT64_C(" ++ toString n ++ "))"
  | .input i => if p.carried.any (·.home == i) then s!"carry{i}" else
      "((vec){0} + (lane_t)(" ++ e.place i ++ "))"

private def node (e : Emitter) (p : Plan) (i : Nat) (term : Term) : String := Id.run do
  let v := word e p
  let assign := s!"const vec t{i} = "
  match term with
  | .read span =>
    return s!"octets bytes{i}; (memcpy)(&bytes{i}, {e.place span.view}.data+at, sizeof bytes{i});\n" ++
      assign ++ s!"__builtin_convertvector(bytes{i}, vec);"
  | .binary op a b =>
    let symbol := match op with | .add => "+" | .sub => "-" | .mul => "*" | .band => "&"
                                | .bor => "|" | .xor => "^" | .shr => ">>" | .shl => "<<" | _ => unreachable!
    let rhs := match op,b with
      | .shr,.literal n | .shl,.literal n => toString (n.toNat%64)
      | _,_ => v b
    return assign ++ v a ++ " " ++ symbol ++ " " ++ rhs ++ ";"
  | .select t yes no =>
    if let some x := t.cExtremum? yes no "vec" v then return assign ++ x ++ ";"
    let cmp := match t.cmp with | .eq => "==" | .lt => "<" | .le => "<="
    let a := v (if t.takeTrue then yes else no)
    let b := v (if t.takeTrue then no else yes)
    return s!"const vec mask{i} = (vec)({v t.left} {cmp} {v t.right});\n" ++
      assign ++ s!"({a} & mask{i}) | ({b} & ~mask{i});"
  | _ => unreachable!

private def group (e : Emitter) (p : Plan) (width : Nat) : String := Id.run do
  let (dst,out) := p.body.singleStore?.get!
  let init := p.carried.toList.map fun c =>
    s!"vec carry{c.home} = " ++ "(vec){0} + " ++ s!"(lane_t)UINT64_C({c.initial});"
  let next := p.carried.toList.map fun c => s!"const vec next{c.home} = {word e p c.next};"
  let commit := p.carried.toList.map fun c => s!"carry{c.home} = next{c.home};"
  return String.intercalate "\n" <|
    [s!"for (; channels-base >= {width}; base += {width}) " ++ "{",
     s!"typedef uint{p.bits}_t lane_t; typedef lane_t vec __attribute__((vector_size({width} * sizeof(lane_t))));",
     s!"typedef uint8_t octets __attribute__((vector_size({width})));"] ++ init ++
    ["for (uint64_t pixel = 0; pixel < pixels; ++pixel) {",
     "const size_t at = (size_t)(base + pixel*channels);"] ++
    (p.body.terms.mapIdx (node e p)).toList ++ next ++
    [s!"const octets output = __builtin_convertvector({word e p out},octets);",
     s!"(memcpy)({e.place dst.view}.data+at,&output,sizeof output);"] ++ commit ++ ["}","}"]

def render (e : Emitter) (p : Plan) : Vive.C.Statement := Id.run do
  let (dst,_) := p.body.singleStore?.get!
  let views := (dst.view :: p.body.reads.toList.map (·.view)).eraseDups
  let fits := views.map fun i => s!"total <= {e.place i}.len"
  let separated := (views.erase dst.view).map fun i =>
    let a := e.place i ++ ".data"; let b := e.place dst.view ++ ".data"
    s!"({a} == {b} || !vv_byte_ranges_overlap({a},total,{b},total))"
  let width := 128 / p.bits
  let widths := ([width,width/2].filter (· ≥ 2)).eraseDups
  let setup := String.intercalate "\n" <| ["#if defined(__clang__) || (defined(__GNUC__) && __GNUC__ >= 9)",
    "{", s!"const uint64_t channels = {e.arg p.stride}, stop = {e.arg p.stop};",
    s!"if ({e.place p.channel} == 0 && channels >= {widths.getLast!} && channels <= UINT64_MAX-stop && stop % channels == 0) " ++ "{",
    "const uint64_t total = stop + channels, pixels = total / channels;",
    "if (" ++ String.intercalate " && " (fits ++ separated) ++ ") {","uint64_t base = 0;"] ++
    widths.map (group e p) ++ [s!"{e.place p.channel} = base; if (base == channels) goto {Vive.C.label p.finish};",
    "}","}","}","#endif"]
  return Vive.C.Statement.text ("\n" ++ setup)

end Vive.Core.Native.ChannelLoop
