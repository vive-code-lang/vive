"""Cross-check checked FLAC frames and the MSB-first bit writer against known PCM and pinned FFmpeg."""
import argparse
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fixtures import verify_reference
from reference import CACHE, ROOT, RELEASE, REVISION

HOST = r"""
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool vive_flac_encode_frame(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*);
bool vive_flac_frame(const uint8_t*,size_t,uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*,uint64_t*);
bool vive_writer(uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
#define sentinel UINT64_C(0x11559933aebbcc78)
static uint64_t arg(const char *s) {return strtoull(s,NULL,10);}
int main(int argc,char **argv) {
    if (!strcmp(argv[1],"overlap")) {
        uint8_t data[160], original[160], packet[84];
        memset(data,0x6b,sizeof(data));memcpy(original,data,sizeof(data));memset(packet,0xac,sizeof(packet));
        uint64_t read=sentinel, written=sentinel;
        assert(!vive_flac_encode_frame(data+1,64,data+2,84,1,44100,32,0,&read,&written));
        assert(!memcmp(data,original,sizeof(data)) && read==sentinel && written==sentinel);
        assert(!vive_flac_encode_frame(data,64,packet,sizeof(packet),1,44100,32,0,&read,&read));
        assert(read==sentinel);
        for(size_t i=0;i<sizeof(packet);i++) assert(packet[i]==0xac);
        return 0;
    }
    if (!strcmp(argv[1],"bits")) {
        assert(argc==7);
        size_t n=arg(argv[2]);uint8_t *buf=malloc(n+2);
        uint64_t position=sentinel;
        memset(buf,0xac,n+2);
        bool ok=vive_writer(buf+1,n,arg(argv[3]),arg(argv[4]),arg(argv[5]),arg(argv[6]),&position);
        assert(buf[0]==0xac && buf[n+1]==0xac);
        if(!ok) assert(position==sentinel);
        printf("%u %llu\n",ok,(unsigned long long)position);
        assert(fwrite(buf+1,1,n,stdout)==n);free(buf);return 0;
    }
    assert(argc==8);
    size_t n=arg(argv[2]),capacity=arg(argv[3]);
    uint64_t channels=arg(argv[4]),rate=arg(argv[5]),count=arg(argv[6]),number=arg(argv[7]);
    uint8_t *src=malloc(n+2),*original=malloc(n+2),*output=malloc(capacity+2);
    memset(src,0xcd,n+2);memset(output,0xac,capacity+2);
    assert(fread(src+1,1,n,stdin)==n);memcpy(original,src,n+2);
    uint64_t read=sentinel,encoded=sentinel;
    bool ok=vive_flac_encode_frame(src+1,n,output+1,capacity,channels,rate,count,number,&read,&encoded);
    assert(!memcmp(src,original,n+2) && output[0]==0xac && output[capacity+1]==0xac);
    if (!ok) {
        assert(read==sentinel && encoded==sentinel);
        for(size_t i=1;i<=capacity;i++) assert(output[i]==0xac);
    } else {
        assert(read==count*channels*2 && read<=n && encoded<=capacity);
        for(size_t i=encoded+1;i<=capacity;i++) assert(output[i]==0xac);
        uint8_t *result=malloc(read+2);memset(result,0x8b,read+2);
        uint64_t audio=sentinel,used=sentinel;
        assert(vive_flac_frame(output+1,encoded,result+1,read,channels,rate,16,
                               count<16?16:count,&audio,&used));
        assert(used==encoded && audio==read && !memcmp(src+1,result+1,read));
        assert(result[0]==0x8b && result[read+1]==0x8b);free(result);
    }
    printf("%u %llu %llu\n",ok,(unsigned long long)read,(unsigned long long)encoded);
    if(ok) assert(fwrite(output+1,1,encoded,stdout)==encoded);
    free(output);free(original);free(src);return 0;
}
"""
WRITER = """
proc writer_probe in dst:mutbytes start:word width:word value:word unary:word result?:word ok = result err =
  eq unary 0 -> field prefix
field:
  call bits_write dst start width value -> done failed
prefix:
  call bits_write_unary dst start width -> done failed
done:
  set result start
  return ok
failed:
  return err
end
"""


def build(tmp, native, cc, sanitize):
    wrapper = tmp / "writer.vive"
    relative = os.path.relpath(ROOT / "core/std/bit_writer.vive", tmp)
    wrapper.write_text(f"import {relative}\n" + WRITER)
    host = tmp / "host.c"
    host.write_text(HOST)
    sources = []
    for module, proc, symbol in ((HERE / "flac_encode.vive", "flac_encode_frame", "vive_flac_encode_frame"),
                                 (HERE / "flac.vive", "flac_frame", "vive_flac_frame"),
                                 (wrapper, "writer_probe", "vive_writer")):
        output = tmp / (proc + ".c")
        with output.open("wb") as dest:
            subprocess.run([native, "export", module, proc, symbol], check=True, stdout=dest)
        sources.append(output)
    exe = tmp / "check"
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer"] if sanitize else []
    subprocess.run([cc, "-std=c11", "-O2", *flags, "-I", ROOT / "core/runtime", *sources,
                    host, "-o", exe], check=True)
    return exe


def encode(exe, pcm, channels, rate, count, number, capacity):
    output = subprocess.check_output([exe, "frame", str(len(pcm)), str(capacity), str(channels),
                                      str(rate), str(count), str(number)], input=pcm)
    result, packet = output.split(b"\n", 1)
    ok, consumed, size = map(int, result.split())
    if not ok:
        return None
    assert consumed == count * channels * 2 and size == len(packet)
    return packet


def bit_cases(exe):
    cases = [(offset, width, 0, 20) for offset in range(8) for width in (0, 1, 7, 8, 9, 16, 31, 63, 64)]
    cases += [(offset, width, 1, 24) for offset in range(8) for width in (0, 1, 7, 8, 63, 64, 65, 120)]
    cases += [(16,0,0,2), (17,0,0,2), (11,6,0,2), (1,65,0,20), (2**64-1,1,0,40),
              (3,13,1,2), (0,2**64-1,1,24)]
    value = 0xf09ac37e13579bdf
    for start, width, unary, size in cases:
        raw = subprocess.check_output([exe,"bits",str(size),str(start),str(width),str(value),str(unary)])
        headline, data = raw.split(b"\n",1); ok, pos = map(int,headline.split())
        count = width + unary
        allowed = (unary or width <= 64) and start + count <= size * 8
        base = ["1" if (0xac & (1 << (7-i%8))) else "0" for i in range(size * 8)]
        assert bool(ok) == bool(allowed), (start,width,unary,size)
        if ok:
            assert pos == start + count
            bits = "0"*width+"1" if unary else (format(value & ((1<<width)-1), f"0{width}b") if width else "")
            base[start:pos] = bits
        assert data == bytes(int("".join(base[i:i+8]),2) for i in range(0,len(base),8))
    return len(cases)


def crc(data, width, polynomial):
    state = 0
    for byte in data:
        state ^= byte << (width-8)
        for _ in range(8):
            state = ((state << 1) ^ (polynomial if state >> (width-1) else 0)) & ((1 << width)-1)
    return state


def inspect(packet):
    assert packet[:2] == b"\xff\xf8"
    block, rate = packet[2] >> 4, packet[2] & 15
    lead = packet[4]; length = 1 if lead < 128 else next(i for i in range(1,8) if not (lead & (128>>i)))
    number = lead if length == 1 else lead & ((1 << (7-length))-1)
    for byte in packet[5:4+length]:
        assert byte >> 6 == 2
        number = (number << 6) | (byte & 63)
    first = 4 + length + {6:1,7:2}.get(block,0) + {12:1,13:2,14:2}.get(rate,0) + 1
    assert crc(packet[:first-1],8,7) == packet[first-1]
    assert crc(packet[:-2],16,0x8005) == int.from_bytes(packet[-2:],"big")
    return dict(frame_number=number, number_bytes=length, first_subframe=packet[first]>>1,
                assignment=packet[3]>>4, rate_code=rate)


def stream(packets, count, channels, rate, block):
    block = max(block, 16)
    fields=(rate<<44)|((channels-1)<<41)|(15<<36)|count
    info = block.to_bytes(2,"big")*2 + bytes(6) + fields.to_bytes(8,"big") + bytes(16)
    return b"fLaC\x80\x00\x00\x22" + info + b"".join(packets)


def reference_pcm(ffmpeg, content):
    return subprocess.check_output([ffmpeg,"-v","error","-xerror","-err_detect","crccheck+explode",
                                    "-f","flac","-i","pipe:0","-f","s16le","-c:a","pcm_s16le","pipe:1"],
                                   input=content)


def packed(*planes):
    return b"".join(struct.pack("<h", value) for frame in zip(*planes) for value in frame)


LEAN_REFERENCE = """
import Vive.Values.Run
open Vive.Values

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args[0]!
  let program ← IO.ofExcept <| check (← readProgram args[1]!)
  let mut cases := 0
  for line in (← IO.FS.readFile (dir / "cases.tsv")).splitOn "\\n" do
    let f := line.splitOn "\\t"
    let source ← IO.FS.readBinFile (dir / (f[0]! ++ ".pcm"))
    let expected ← IO.FS.readBinFile (dir / (f[0]! ++ ".dst"))
    let initial : ByteArray := ⟨Array.replicate expected.size 172⟩
    let word := fun i => (f[i]!.toNat!).toUInt64
    let depth := if f.length == 7 then 16 else word 7
    let (name, extra) : String × List HostInput := if f.length == 7 then ("flac_encode_frame", [])
      else ("flac_encode_frame_mode", [.word (word 8)])
    let args : List HostInput := [.bytes source, .mutbytes initial, .word (word 1), .word (word 2)]
      ++ (if f.length == 7 then [] else [.word depth]) ++ [.word (word 3), .word (word 4)] ++ extra
    let (r, views) ← IO.ofExcept <| runHostObserved program name args 50000000 { denyAttempt := some 0 }
    let yes := f[5]! == "1"
    let outputs := if yes then [("pcmBytes", word 1 * word 3 * (depth / 8)), ("frameBytes", word 6)] else []
    unless r.fault.isNone && r.ok == yes && r.outputs == outputs &&
        r.allocationsAttempted == 0 && r.elementsHeld == 0 && views[0]!.data == source.data &&
        views[1]!.data == expected.data do
      throw <| IO.userError s!"{f[0]!}: {repr r}"
    cases := cases + 1
  IO.println s!"Lean reference: {cases} exact frame outputs/refusals; zero allocation attempts"
"""


def replay_reference(tmp, lake, rows):
    driver = tmp / "reference.lean"
    driver.write_text(LEAN_REFERENCE)
    (tmp/"cases.tsv").write_text("\n".join("\t".join(map(str,row)) for row in rows))
    subprocess.run([lake, "env", "lean", "--run", driver, tmp, HERE/"flac_encode.vive"],
                   cwd=ROOT/"core", check=True)
    return len(rows)


def reference_cases(tmp, exe, lake, ffmpeg):
    rows = []
    randoms = random.Random(7421)
    for index, (channels, count, number, mode) in enumerate([
            (1, 1, 127, "constant"), (1, 36, 128, "noise"), (1, 38, 2048, "ramp"),
            (2, 69, 65536, "side"), (2, 70, 2**31-1, "noise"), (2, 70, 0, "short"),
            (1, 32, 3, "truncated"), (1, 32, 2**31, "bad-number")]):
        left = [(-100 if mode == "constant" else i*13-220 if mode == "ramp" else
                 randoms.randrange(-32000, 32000)) for i in range(count)]
        right = [v-2 if mode == "side" else randoms.randrange(-32768,32768) for v in left]
        source = packed(*([left] if channels == 1 else [left, right]))
        if mode == "truncated":
            source = source[:-1]
        cap = 2 if mode == "short" else count*channels*2+20
        rate = 700003 if mode == "side" else 44100
        packet = encode(exe,source,channels,rate,count,number,cap)
        assert (packet is None) == (mode in {"short","truncated","bad-number"})
        if packet is not None:
            assert reference_pcm(ffmpeg,stream([packet],count,channels,rate,count)) == source
        size = len(packet or b"")
        (tmp/f"{index}.pcm").write_bytes(source)
        (tmp/f"{index}.dst").write_bytes((packet or b"") + b"\xac"*(cap-size))
        rows.append([index,channels,rate,count,number,int(packet is not None),size])
    return replay_reference(tmp, lake, rows)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-c", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    parser.add_argument("--reference",type=Path,default=CACHE/"build/ffmpeg")
    parser.add_argument("--cc",default=os.environ.get("CC","cc"))
    parser.add_argument("--sanitize",action="store_true")
    parser.add_argument("--lake",type=Path,help="Also run independent Lean reference encoding and refusal cases.")
    parser.add_argument("--report",type=Path)
    args=parser.parse_args()
    ff=args.reference.resolve();verify_reference(ff)
    rng=random.Random(129529)
    with tempfile.TemporaryDirectory(prefix="vive-flac-encode-") as directory:
        exe=build(Path(directory).resolve(),args.native_c.resolve(),args.cc,args.sanitize)
        check_bits=bit_cases(exe)
        subprocess.run([exe, "overlap"], check=True)
        noise=[rng.randrange(-32768,32768) for _ in range(257)]
        corr=[(i*37)%22000-11000 for i in range(1024)]
        wide_left, wide_right = noise.copy(), noise.copy()
        wide_left[40], wide_right[40] = 32767, -32768
        wide_left[150], wide_right[150] = -32768, 32767
        mono=[
            ("constant",[-32768]*256,0), ("verbatim",noise,1),
            ("fixed0",[rng.randrange(-3,4) for _ in range(256)],8),
            ("fixed1",[1000*(i//25%2) for i in range(256)],9),
            ("fixed2",[i*19-1300 for i in range(128)],10),
            ("fixed3",[i*i-1000 for i in range(99)],11),
            ("fixed4",[i**3-500 for i in range(30)],12),
            ("single",[32767],0), ("maximum",[0]*65535,0),
        ]
        rows=[]; refusals=0
        for name,planes,expected in [(name,[xs],kind) for name,xs,kind in mono]+[
                ("left-side",[corr,[x-3 for x in corr]],None),
                ("independent",[noise,[rng.randrange(-32768,32768) for _ in noise]],None),
                ("wide-side",[wide_left,wide_right],None)]:
            n=len(planes[0]);ch=len(planes);pcm=packed(*planes)
            packet=encode(exe,pcm,ch,44100,n,0,len(pcm)+20)
            assert packet is not None
            head=inspect(packet)
            if expected is not None: assert head["first_subframe"]==expected,(name,head)
            if name in ("left-side","wide-side"): assert head["assignment"]==8
            if name=="independent": assert head["assignment"]==1
            assert reference_pcm(ff,stream([packet],n,ch,44100,n))==pcm
            # Exact capacity must work even with extra unread source bytes.
            assert encode(exe,pcm+b"tail",ch,44100,n,0,len(packet))==packet
            assert encode(exe,pcm,ch,44100,n,0,len(packet)-1) is None
            refusals+=1
            rows.append(dict(name=name,pcm_bytes=len(pcm),frame_bytes=len(packet),**head))
        # Fixed-block progression includes a short final frame. Decode the whole
        # stream in a single stock invocation, beyond the per-frame checked replay.
        chunks=[packed(corr[i:i+256],[x-3 for x in corr[i:i+256]]) for i in range(0,1024,256)]
        chunks.append(packed([-32768,32767,-1],[32767,-32768,2]))
        packets=[encode(exe,pcm,2,48000,len(pcm)//4,num,len(pcm)+20) for num,pcm in enumerate(chunks)]
        assert [inspect(p)["frame_number"] for p in packets]==list(range(len(chunks)))
        assert reference_pcm(ff,stream(packets,1027,2,48000,256))==b"".join(chunks)
        pcm=packed([-5]*32)
        numbers=[0,127,128,2047,2048,65535,65536,2**21-1,2**21,2**26-1,2**26,2**31-1]
        for number in numbers:
            pk=encode(exe,pcm,1,44100,32,number,84); assert inspect(pk)["frame_number"]==number
        rate_codes={}
        for rate in [1,44100,48000,96000,12345,131000,192010,655350,700003,1048575]:
            pk=encode(exe,pcm,1,rate,32,0,84); rate_codes[str(rate)]=inspect(pk)["rate_code"]
            assert reference_pcm(ff,stream([pk],32,1,rate,32))==pcm
        for args_ in [(pcm,0,44100,32,0,84),(pcm,3,44100,32,0,84),(pcm,1,0,32,0,84),
                      (pcm,1,1048576,32,0,84),(pcm,1,44100,0,0,84),(pcm,1,44100,65536,0,84),
                      (pcm,1,44100,32,2**31,84),(pcm[:-1],1,44100,32,0,84),(pcm,1,44100,32,0,0)]:
            assert encode(exe,*args_) is None;refusals+=1
        interpreted = reference_cases(Path(directory).resolve(),exe,args.lake.resolve(),ff) if args.lake else None
    report=dict(upstream=f"FFmpeg {RELEASE}",upstream_commit=REVISION,bit_writer_cases=check_bits,
                frame_invalid_or_one_byte_short=refusals,host_alias_refusals=2,reference_cases=interpreted,full_stream_frames=len(chunks),coded_numbers=numbers,
                rate_codes=rate_codes,frames=rows,sanitizers=["address","undefined"] if args.sanitize else [],
                replay="Independent stock FFmpeg with CRC verification plus checked Vive decoder, exact PCM bytes.")
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True)
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{check_bits} bit writer cases; {len(rows)} frame workloads and {len(chunks)} consecutive frames; "
          f"{refusals} untouched-output refusals; both decoders matched PCM.")


if __name__=="__main__":
    main()
