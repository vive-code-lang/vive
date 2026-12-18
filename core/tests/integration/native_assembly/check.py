"""Exercise instruction selection, typed operands, authority and both exits."""
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
ISSUER = CORE / ".lake/build/bin/nativeC"
SOURCE = HERE / "main.vive"


def run_main(exe, generated, *flags):
    subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-I", CORE / "runtime",
                    *flags, "-x", "c", "-", "-o", exe], input=generated, check=True)
    return int(subprocess.check_output([exe]))


def check_table(tmp):
    exe = tmp / "table"
    for provider in ["byte_translate", "native/byte_translate"]:
        source = CORE / "std" / (provider + ".vive")
        result = subprocess.check_output([ISSUER, "export", source, "byte_lookup_rows", "vive_lookup",
                                          "--trust-asm-module", source])
        subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-I", CORE / "runtime",
                        "-x", "c", "-", HERE / "lookup.c", "-o", exe], input=result, check=True)
        subprocess.run([exe], check=True)


def check_memory_inputs(tmp):
    source = HERE / "memory_inputs.vive"
    command = [ISSUER, "export", source, "apply", "vive_apply"]
    denied = subprocess.run(command, capture_output=True)
    assert denied.returncode and b"--trust-asm-module" in denied.stderr
    generated = subprocess.check_output([*command, "--trust-asm-module", source])
    program = generated + (HERE / "memory_inputs.c").read_bytes()
    for flags in ([], ["-DVIVE_DISABLE_ASM"]):
        assert run_main(tmp / "snapshot", program, *flags) == 1

    original = source.read_text()
    clause = next(line for line in original.splitlines() if "operand rm" in line)
    bad = tmp / "choice.vive"
    invalid = (
        (b"operand rm", ("rm sum", "rm dst", "rm dst_len", "rm missing", "m v0", "rm")),
        (b"operand scratch", ("scratch sum", "scratch missing")),
        (b"conflicting operand", ("rm v0\n  operand scratch v0", "scratch v0\n  operand rm v0")),
    )
    for error, choices in invalid:
        for choice in choices:
            bad.write_text(original.replace(clause, "  operand " + choice))
            result = subprocess.run([ISSUER, "export", bad, "apply", "vive_apply", "--trust-asm-module", bad],
                                    capture_output=True)
            assert result.returncode and error in result.stderr


def check_headers(tmp):
    source = tmp / "alias.vive"
    command = [ISSUER, "export", source, "apply", "vive_apply", "--trust-asm-module", source]
    body = """type Area = mutbytes
signature Write(edit dst:Area, src:word) -> answer:word
asm fn put:Write
  target x86_64
  instructions
    movq %[src], (%[dst])
    movq %[src], %[answer]
end
pub fn apply(edit dst:Area, src:word) -> answer:word
  guard dst.len >= 8
  return put(edit dst, src)
"""
    source.write_text(body)
    subprocess.check_output(command)
    physical = body.replace("return put(edit dst, src)", "invoke put(dst, src, answer) ?")
    source.write_bytes(physical.replace("\n", "\r\n").encode())
    typed = subprocess.check_output(command)
    source.write_text(physical.replace("asm fn put:Write", "asm proc put in dst:Area src:word answer?:word ok = answer err ="))
    assert subprocess.check_output(command) == typed
    direct = """asm fn put:Write
  static enabled := (
    1 + 1)
  static if (enabled ==
    2)
    target x86_64
    | movq %[src], (%[dst])
    | movq %[src], %[answer]
  static else
    target aarch64
    | str %[src], [%[dst]]
    | mov %[answer], %[src]
end
"""
    selection = """asm fragment CopyTo slot
  |> movq %[src], %[{slot}]
family Store copy
  asm fn put:Write
    target x86_64
    instructions
      /*
      expand Inactive()
      */
      static for direct slot in [0 dst,
        1 answer]
        static if direct != 0
          /* output */ expand copy slot
        static else
          movq %[src], (%[{slot}])
      static if false
        expand Missing
  end
instantiate Store CopyTo
"""
    supplied = "asm fragment Block\n  instructions\n    ..body\n" + selection.replace(
        "    instructions\n", "    expand Block\n")
    loop = supplied.replace("family Store copy", "static for copy T in [CopyTo word]").replace(
        "instantiate Store CopyTo\n", "").replace("put:Write", "put(edit dst:Area,\n      src:T) -> answer:word")
    for declarations in (direct, selection, supplied, loop):
        source.write_text(physical[:physical.index("asm")] + declarations + physical[physical.index("pub fn apply"):])
        assert subprocess.check_output(command) == typed
    # The caller supplies the instruction block. Its operand keeps its
    # name even when it matches the fragment's length parameter.
    source.write_text("""asm fragment Add static src
  static for i in (
    0)..(
    src)
    add %[result], %[src], #(8*{i})
asm fragment Arm arch
  target arch
  instructions
    expand Add (1 + 1)
asm fn step(src:word) -> result:word
  expand Arm aarch64
end
pub fn apply(src:word) -> result:word
  return step(src)
""")
    arm = subprocess.check_output(command)
    assert b"add %[result], %[src], #(8*0)" in arm and b"add %[result], %[src], #(8*1)" in arm
    assembly = source.read_text()
    source.write_text(assembly.replace("Arm arch\n  target arch", "Arm target\n  target {target}"))
    assert subprocess.check_output(command) == arm
    forged = assembly.replace("Arm arch\n  target arch", "Arm marker arch\n  tar{marker} {arch}")
    source.write_text(forged.replace("Arm aarch64", "Arm get aarch64"))
    refused = subprocess.run(command, capture_output=True)
    assert refused.returncode and b"write 'target' directly" in refused.stderr
    source.write_text("""asm fn copy_bits src:word -> result:word
  target __mips64 __mips_hard_float
  instructions first second:!$f[0..2]
    dmtc1 %[src], @first
    mov.d @second, @first
    dmfc1 %[result], @second
end
pub fn apply(src:word):word => copy_bits(src)
""")
    mips = subprocess.check_output(command)
    assert b"mov.d $f1, $f0" in mips and b'"$f0", "$f1"' in mips
    source.write_text(body.replace("Write(edit dst", "Write(dst").replace("put(edit dst", "put(dst"))
    refused = subprocess.run(command, capture_output=True)
    assert refused.returncode and b"requires edit" in refused.stderr


def check_imports(tmp):
    # The inactive instruction leaves the later signature count and
    # worker destination in their own scopes.
    (tmp / "palette.vive").write_text("""codes Ink = Red=7
fn lanes():word => 50
pub family Paint Source item
  asm fn lanes -> width:word
    target x86_64
    instructions
      .if 0
      (
      .endif
      static for color in [Ink Source]
        static n := color::Red
        movq ${n}, %[width]
  end
  pub signature Pixels(values:word[Ink::Red])
  pub fn value():word
    item:word := lanes()
    return item
record Swatch shade:word derive copy forget
pub asm fragment Tint
  static for field index in Swatch(..)
    static n := Ink::Red
    movq ${n}, %[width]
""")
    leaf = tmp / "tint.vive"
    leaf.write_text("""import palette (Tint)
codes Ink = Red=3
asm fn ink_leaf -> width:word
  target x86_64
  instructions
    expand Tint
end
pub fn ink():word => ink_leaf()
""")
    source = tmp / "colors.vive"
    source.write_text("""import palette (Paint)
import tint (ink)
codes Ink = Red=3
instantiate Paint Ink stored
pub fn main():word => value() *% 10 +% ink()
""")
    generated = subprocess.check_output([ISSUER, source, "--trust-asm-module", source, "--trust-asm-module", leaf])
    assert generated.count(b'movq $7,') == 2 and b'movq $3,' in generated
    if platform.machine().lower() in {"amd64", "x86_64"}:
        assert run_main(tmp / "colors", generated) == 37


def check_immediates(tmp):
    (tmp / "bits.vive").write_text("""asm fragment Send(op,mask)
  |> {op} ${mask}, %[width]
pub static table Steps
  dd 010
  nd 15
asm fragment `Load-Word`(static n)
  | movq $29, %[width]
asm fragment Start(op,static n)
  expand op(n)
pub asm fragment Bits(ops,op,static start=010)
  expand Start(op,start)
  static for part mask in ops
    expand Send(a{part}q,mask)
""")
    source = tmp / "digits.vive"
    source.write_text("""import bits (Bits,Steps)
asm fragment `Load-Word`(static n)
  |> movq ${n}, %[width]
asm fn digits -> width:word
  target x86_64
  expand Bits(Steps,`Load-Word`)
end
pub fn main():word => digits()
""")
    code = subprocess.check_output([ISSUER, source, "--trust-asm-module", source])
    assert b"movq $10," in code and b"addq $010," in code
    if platform.machine().lower() in {"amd64", "x86_64"}:
        assert run_main(tmp / "digits", code) == 2  # (10 + 0o10) & 15


def check():
    reference = subprocess.check_output([ISSUER, "reference", SOURCE, "main"])
    assert json.loads(reference) == {"status": "ok", "result": 99}
    for flags in ([], ["--trust-foreign-module", SOURCE]):
        refused = subprocess.run([ISSUER, SOURCE, *flags], capture_output=True)
        assert refused.returncode and b"--trust-asm-module" in refused.stderr
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        check_table(tmp)
        check_headers(tmp)
        check_imports(tmp)
        check_immediates(tmp)
        check_memory_inputs(tmp)
        supported = platform.machine().lower() in {"arm64", "aarch64", "amd64", "x86_64"}
        for source, answer in ((SOURCE, 0x0807060504030201),
                               (HERE / "integers.vive", (1 << 64) - 12),
                               (HERE / "exchange.vive", 0x0000000500000005)):
            generated = subprocess.check_output([ISSUER, source, "--trust-asm-module", source])
            assert run_main(tmp / "scalar", generated) == (answer if supported else 99)
            assert run_main(tmp / "scalar", generated, "-DVIVE_DISABLE_ASM") == 99
        lanes = HERE / "lanes.vive"
        generated = subprocess.check_output([ISSUER, lanes, "--trust-asm-module", lanes])
        assert b'%%r8 /* width */' in generated
        assert b'0: movq %%r8, %%r9' in generated
        exe = tmp / "lanes"
        assert run_main(exe, generated) in (1, 12, 16)
        assert run_main(exe, generated, "-DVIVE_DISABLE_ASM") == 1
        if platform.machine().lower() in {"amd64", "x86_64"}:
            # C11 translates ??- to ~ before reading ordinary string literals.
            marker = tmp / "marker.vive"
            marker.write_bytes(b"""asm fn mark() -> result:word
  target x86_64
  | movzbl 1f(%%rip), %k[result]
  instructions
    jmp 2f
    1: .ascii "??-"
    2:
end
pub fn main():word => mark()
""".replace(b"\n", b"\r\n"))
            literal = subprocess.check_output([ISSUER, marker, "--trust-asm-module", marker])
            assert run_main(tmp / "marker", literal) == ord("?")
            # Each alternative only writes a constant, even on a baseline host.
            for support, answer in (("1", 16), ('__builtin_strcmp(f,"avx512cd")', 12),
                                    ('!__builtin_strcmp(f,"avx512cd")', 1)):
                assert run_main(exe, generated, f"-D__builtin_cpu_supports(f)={support}") == answer
        variant = tmp / "parts.vive"
        source = lanes.read_text()
        omitted = source.replace("static if part != 0", "static if true")
        variant.write_text(omitted)
        unexpected = subprocess.run([ISSUER, variant, "--trust-asm-module", variant], capture_output=True)
        assert unexpected.returncode and b"selected no ..body" in unexpected.stderr
        variant.write_text(omitted.replace("      |> {instruction} $0, %[width]\n", ""))
        subprocess.check_output([ISSUER, variant, "--trust-asm-module", variant])
        variant.write_text(source.replace("static if part != 0", "static if false"))
        repeated = subprocess.run([ISSUER, variant, "--trust-asm-module", variant], capture_output=True)
        assert repeated.returncode and b"can select ..body only once" in repeated.stderr
        for parts, error in (("[8 4]", None), ("Absent", b"unknown table or code family"),
                             ("[(4, 2)]", b"expected ), found ,")):
            variant.write_text(source.replace("expand WideLane(wide, Divisors)", f"expand WideLane(wide, {parts})"))
            result = subprocess.run([ISSUER, variant, "--trust-asm-module", variant], capture_output=True)
            if error:
                assert result.returncode and error in result.stderr
            else:
                result.check_returncode()
                if platform.machine().lower() in {"amd64", "x86_64"}:
                    assert run_main(exe, result.stdout, "-D__builtin_cpu_supports(f)=1") == 8
        refused = subprocess.run([ISSUER, "export-many", HERE / "drop_parent.vive", tmp, "test", "vive_drop"],
                                 capture_output=True)
        assert refused.returncode and b"live read span or reference" in refused.stderr
        segments = HERE / "segments.vive"
        subprocess.run([ISSUER, "export-many", segments, tmp, "first_word", "vive_first_word",
                        "last_stop", "vive_last_stop", "--trust-asm-module", segments], check=True)
        conversion = CORE / "std/native/float_to_int.vive"
        subprocess.run([ISSUER, "export-many", HERE / "conversions.vive", tmp,
                        "convert", "vive_convert", "convert_pair", "vive_convert_pair",
                        "--trust-foreign-module", conversion, "--trust-asm-module", conversion], check=True)
        for flags in ([], ["-DVIVE_DISABLE_ASM"]):
            exe = tmp / "segments"
            subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-I", CORE / "runtime",
                            "-I", tmp, *flags, tmp / "vive_first_word.c", tmp / "vive_last_stop.c",
                            HERE / "segments.c", "-o", exe],
                           check=True)
            subprocess.run([exe], check=True)
            exe = tmp / "conversions"
            subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-I", CORE / "runtime",
                            *flags, tmp / "vive_convert.c", tmp / "vive_convert_pair.c",
                            HERE / "conversions.c", "-lm", "-o", exe], check=True)
            subprocess.run([exe], check=True)
        bad = tmp / "bad.vive"
        roles = "width spare:%r[8..10]"
        opened = source.replace(roles, ".. " + roles).replace("@width", "width").replace("@spare", "spare")
        variant.write_text(opened)
        assert subprocess.check_output([ISSUER, variant, "--trust-asm-module", variant]) == generated
        combined = opened.replace("  clobber r[8..10]\n", "").replace("spare:%", "spare:!%")
        variant.write_text(combined)
        assert subprocess.check_output([ISSUER, variant, "--trust-asm-module", variant]) == generated
        for binding, message in (
            ("width spare:!%r[8..9]", b"expected 1 register roles"),
            ("width:%r[8..10]", b"expected 2 register roles"),
            ("width width:%r[8..10]", b"duplicate register role"),
            ("width:%[width]", b"invalid register spelling"),
        ):
            bad.write_text(lanes.read_text().replace(roles, binding))
            refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
            assert refused.returncode and message in refused.stderr
        probe = tmp / "probe.vive"
        header = "/* Bind the GNU roles.\n*/instructions width"
        probe.write_text(lanes.read_text().replace("  instructions width", header).replace("0: movq @width, @spare", """0: movq @width, @spare
    nop; width: nop
// A source comment at the margin leaves the GNU block open.
/* The next indented comment belongs to the assembler. */
    /* here */ width: nop
    "width": nop
    jmp width
    nop # text, @width
    add #64, @width
    .literal @width, @spare
    width width(%r8,@spare,4), @width
    load [ @width, #4 ], [@spare]
    masked @width{@spare}{z}, (@width+1,@other)
    width 'abc, @spare, def', @width
    masked @width{%k1}{z}, @spare
    | width @width, @spare
    mark%=: mov %k[width], @spare
  instructions .. width r8:%r[8..10]
    r8: movq %r8, r8
    1: masked width{%k1}{z}, @r8
    width width(%r8,r8,4), width
    movq $r8, r8
    width 'abc, r8, def', width
    .literal width, r8
    | jmp r8
  instructions
    spare @width, @spare"""))
        text = subprocess.check_output([ISSUER, probe, "--trust-asm-module", probe])
        for row in (
            b"nop; width: nop", b"/* here */ width: nop", br'\"width\": nop', b"jmp width",
            b"nop # text, @width", b"add #64, %%r8", b".literal @width, @spare",
            b"load [ %%r8, #4 ], [%%r9]", b"masked %%r8%{%%r9%}%{z%}, (@width+1,@other)",
            b"width width(%%r8,%%r9,4), %%r8", b"width 'abc, @spare, def', %%r8",
            b"masked %%r8%{%%k1%}%{z%}, %%r9", b"width @width, @spare",
            b"mark%=: mov %k[width], %%r9", b"spare @width, @spare",
            b"r8: movq %%r8, %%r9", b"1: masked %%r8%{%%k1%}%{z%}, %%r9",
            b"width width(%%r8,r8,4), %%r8", b"movq $r8, %%r9",
            b"width 'abc, r8, def', %%r8", b".literal width, r8", b"jmp r8",
        ):
            assert row in text, row
        # A fragment outside an assembly procedure still substitutes the name.
        ordinary = tmp / "ordinary.vive"
        ordinary.write_text("""places: word
fragment Select(place result, syntax
instructions)
  if result != 0
    result = instructions
  else
    /*
    expand Inactive()
    */
    result = 3
pub fn main() -> result
  result = 1
  expand Select(result, 7)
""")
        result = subprocess.check_output([ISSUER, "reference", ordinary, "main"])
        assert json.loads(result) == {"status": "ok", "result": 7}
        bad.write_text(lanes.read_text().replace("target x86_64 cpu.avx2", "instructions"))
        refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
        assert refused.returncode and b"expected an indented assembly instruction" in refused.stderr
        bad.write_text(lanes.read_text().replace("k[1..3]", "k[3..1]"))
        refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
        assert refused.returncode and b"invalid register clobber" in refused.stderr
        for invalid in ('"movq"', '1+2'):
            bad.write_text(lanes.read_text().replace("LaneProbe(movq,", f"LaneProbe({invalid},"))
            refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
            assert refused.returncode and b"needs an integer or identifier" in refused.stderr
        bad.write_text(lanes.read_text().replace("in - ok - err -", "in x:word ok = err =")
                       .replace("call supported ->", "call supported 0 ->"))
        refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
        assert refused.returncode and b"empty assembly implementation" in refused.stderr
        bad.write_text(SOURCE.read_text().replace("bswapq %[y]", "bswapq %[absent]"))
        refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
        assert refused.returncode and b"unknown assembly operand 'absent'" in refused.stderr
        bad.write_text(SOURCE.read_text().replace("movq %[x], %[y]\n  | bswapq %[y]", "movq %[x], %[y"))
        refused = subprocess.run([ISSUER, bad, "--trust-asm-module", bad], capture_output=True)
        assert refused.returncode and b"unterminated named assembly operand" in refused.stderr
    print("Typed assembly, scoped grant, native execution and portable refusal passed.")


if __name__ == "__main__":
    check()
