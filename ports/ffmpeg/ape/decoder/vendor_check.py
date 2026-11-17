"""Round-trip complete test streams with Monkey's Audio 13.43 and both registered decoders."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import random
import re
import subprocess
import wave


def samples(depth, channels, count, profile):
    out = bytearray()
    limit = 1 << (depth - 1)
    rng = random.Random(312 + channels)
    for i in range(count):
        for channel in range(channels):
            j = 0 if profile == 'pseudo' else channel
            if profile == 'silence':
                value = 0
            elif profile == 'noise':
                value = rng.randrange(-limit, limit)
            else:
                k = (i + j * 17) % 733
                value = (k*k*(j+3) + (i//23)*(i%13) - 1327) % (limit*2) - limit
            if depth == 8:
                out.append(value + 128)
            else:
                out.extend((value & ((1 << depth) - 1)).to_bytes(depth // 8, 'little'))
    return bytes(out)


def vendor(mac, source, file, decoded, level, raw, channels, depth, reuse):
    if not reuse:
        with wave.open(str(source), 'wb') as f:
            f.setparams((channels, depth // 8, 44100, 0, 'NONE', 'not compressed'))
            f.writeframes(raw)
        subprocess.run([mac, source, file, '-c' + str(level), '-threads=1'], check=True, capture_output=True)
    subprocess.run([mac, file, '-v'], check=True, capture_output=True)
    subprocess.run([mac, file, decoded, '-d', '-threads=1'], check=True, capture_output=True)
    with wave.open(str(decoded), 'rb') as f:
        assert (f.getsampwidth() * 8, f.getnchannels(), f.readframes(f.getnframes())) == (depth, channels, raw)


def decode(program, file, fmt, policy, raw, limit):
    p = subprocess.run([program, '-nostdin', '-v', 'error', '-threads', '1', '-err_detect', policy,
                        '-max_samples', str(limit), '-i', file, '-map', '0:a:0', '-c:a', 'pcm_' + fmt, '-f', fmt, 'pipe:1'], capture_output=True)
    notes = sorted(re.sub(rb' @ 0x[0-9a-fA-F]+\]', b']', p.stderr).decode(errors='replace').splitlines())
    first = next((i for i, (x, y) in enumerate(zip(p.stdout, raw)) if x != y), None)
    detail = dict(rc=p.returncode, pcm=len(p.stdout), vendor_equal=p.stdout == raw, first_difference=first, notes=notes)
    return detail, p.stdout


def qualify(case, work, mac, programs, reuse):
    depth, channels, profile, level = case
    name = f"{depth}-{channels}-{profile}-{level}"
    count = 73761 if profile == "music" else 10007
    raw = samples(depth, channels, count, profile)
    file = work / (name + ".ape")
    with TemporaryDirectory(dir=work) as tmp:
        tmp = Path(tmp)
        vendor(mac, tmp / "source.wav", file, tmp / "decoded.wav", level, raw,
               channels, depth, reuse)
    fmt = {8: "u8", 16: "s16le", 24: "s24le"}[depth]
    runs = []
    for limit in (4608, 997):
        for policy in ("crccheck", "crccheck+explode"):
            stock, _ = decode(programs[0], file, fmt, policy, raw, limit)
            checked, _ = decode(programs[1], file, fmt, policy, raw, limit)
            runs.append(dict(limit=limit, policy=policy, stock=stock, surface=checked))
    return dict(file=file.name, depth=depth, channels=channels, samples=count,
                compression_level=level, profile=profile, runs=runs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("out", "mac", "stock", "checked"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--reuse", action="store_true")
    a = p.parse_args()
    out = a.out.resolve()
    media = out / "media"
    media.mkdir(parents=True, exist_ok=True)
    cases = [(depth, ch, signal, level) for depth in (8, 16, 24) for ch in (1, 2)
             for signal in (("music", "silence", "noise", "pseudo") if ch == 2 else ("music", "silence", "noise"))
             for level in (1000, 2000, 3000, 4000, 5000)]
    programs = [a.stock.resolve() / "ffmpeg", a.checked.resolve() / "ffmpeg"]
    with ThreadPoolExecutor() as pool:
        rows = list(pool.map(lambda c: qualify(c, media, a.mac.resolve(), programs, a.reuse), cases))
    (out / "vendor.json").write_text(json.dumps(rows, indent=2) + "\n")
    runs = [r for row in rows for r in row["runs"]]
    for limit in (4608, 997):
        selected = [r for r in runs if r["limit"] == limit and r["policy"] == "crccheck+explode"]
        print(limit, {arm: sum(r[arm]["vendor_equal"] and r[arm]["rc"] == 0 and not r[arm]["notes"]
                               for r in selected) for arm in ("stock", "surface")}, "of", len(selected))
    raise SystemExit(int(any(not r["surface"]["vendor_equal"] or r["surface"]["rc"] or
                             r["surface"]["notes"] for r in runs)))
