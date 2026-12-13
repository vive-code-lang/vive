"""Compare byte predicates with scalar Core, including live cursors, terminal bytes and short-view writes."""
import argparse
from pathlib import Path
import sys
import tempfile

CORE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import check_accesses

CHECKED = """pub fn mark src:mutbytes stop seed:word -> result:word
  i := 0
  count := seed
  while i < stop && src[i] < 128
    src[i] = 1
    count++
    i++
  return count

pub fn prefix src:mutbytes stop start:word -> result:word
  i := start
  byte := 231
  while i < stop
    byte = word(src[i])
    if byte > 132 break
    i++
  return (i << 8) ^ byte
"""

def source(name, test, bump_first):
    predicate = f"  {test} -> {'head' if bump_first else 'bump'} mismatch\n"
    bump = "  add i i 1\n"
    tail = bump + predicate if bump_first else predicate + "bump:\n" + bump + "  jump head\n"
    return f"""pub proc {name} in data:mutbytes stop:word start:word out?:word ok = out err =
  locals i:word byte:word value:word
  set i start
  set byte 231
head:
  lt i stop -> load done
load:
  bytes.load byte data i else short
{tail}mismatch:
  bytes.store data 0 byte ?
  jump done
done:
  shl out i 8
  xor out out byte
  return ok
short:
  and value i 255
  bytes.store data 0 value ?
  return err
end
"""

def cases(name, seed, accepts, bump_first):
    # Cross the initial 16 bytes, two full 128-byte batches and a short tail.
    for size in (0,7,8,9,16,25,273):
        misses = (15,16,143,144,271,272,273) if size == 273 else range(size + 1)
        for miss in misses:
            data = bytearray([seed] * size)
            if miss < size:
                data[miss] = next(x for x in range(256) if not accepts(x))
            for start, stop in ((0,size),(1,size),(2, size+1),(size,0)):
                result = None
                after = data.copy()
                i, byte = start, 231
                while i < stop:
                    if i >= size:
                        if size: after[0] = i & 255
                        break
                    byte = data[i]
                    if bump_first: i += 1
                    if not accepts(byte):
                        after[0] = byte
                        result = i << 8 ^ byte
                        break
                    if not bump_first: i += 1
                else:
                    result = i << 8 ^ byte
                yield name,bytes(data),stop,start,result,bytes(after)
                if name == "unaligned_limit":
                    yield "prefix", bytes(data), stop, start, result, bytes(data)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc",default="cc")
    args = parser.parse_args()
    variants = (("low","lt byte 128",65,lambda b:b<128,True),
                ("upper","lt 191 byte",231,lambda b:b>=192,False),
                ("padding","eq byte 37",37,lambda b:b==37,True),
                ("unaligned_limit","le byte 132",127,lambda b:b<=132,False))
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        program = work/"runs.vive"
        program.write_text(CHECKED + "".join(source(name,test,bump) for name,test,_,_,bump in variants))
        rows = [row for name,_,seed,accepts,bump in variants for row in cases(name,seed,accepts,bump)]
        # The independent counter can overflow after a visible byte write.
        data = b"A" * 33
        maximum = 2**64 - 1
        for room in (0,15,16,17,32,33):
            written = min(room + 1, len(data))
            result = maximum if room == len(data) else None
            rows.append(("mark", data, len(data), maximum-room, result, b"\x01"*written + data[written:]))
        check_accesses(CORE, args.cc, work, program, rows)

if __name__ == "__main__":
    main()
