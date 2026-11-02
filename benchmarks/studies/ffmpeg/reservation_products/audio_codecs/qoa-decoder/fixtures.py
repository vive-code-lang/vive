"""Recreate the original seeded QOA packet, rate-change and drift streams."""
import hashlib
import random
import shutil
import struct
import urllib.request

def header(ch,hz,n,size):return bytes([ch])+hz.to_bytes(3,'big')+struct.pack('>HH',n,size)

def packet(rng,ch,hz,n):
    h=[];w=[]
    for c in range(ch):
        h.append([rng.randint(-8192,8191) for _ in range(4)])
        w.append([rng.randint(-1024,1024),rng.randint(-1024,1024),-8192,16384])
    groups=(n+19)//20
    body=b''.join(struct.pack('>8h',*h[c],*w[c]) for c in range(ch))
    for group in range(groups):
        for c in range(ch):
            value=(group+c+rng.randrange(16))%16
            for _ in range(20):value=(value<<3)|rng.randrange(8)
            body+=value.to_bytes(8,'big')
    return header(ch,hz,n,8+len(body))+body

def write(study, args, directory):
    directory.mkdir(parents=True, exist_ok=True)
    rng = random.Random(520031)
    counts = (1, 19, 20, 21, 39, 40, 41, 907, 5120, 87)
    for channels in range(1, 9):
        rate = (8000, 44100, 48000, 96000)[channels % 4]
        frames = [packet(rng, channels, rate, count) for count in counts]
        if channels == 8:
            (directory / "generated-8ch.qoa").write_bytes(b"qoaf" + struct.pack(">I", sum(counts)) + b"".join(frames))
    streams = (
        ("fixed", [(1,48000,5120),(1,48000,87)]),
        ("rate", [(2,48000,5120),(2,24000,5120),(2,48000,77)]),
        ("channels", [(1,48000,5120),(2,48000,5120),(8,48000,77)]),
        ("mixed", [(2,48000,5120),(1,44100,5120),(8,32000,5120),(1,96000,5120),(2,44099,77)]),
        ("drift", [(1,44100,5120)] * 41 + [(1,44100,59)]),
    )
    rng = random.Random(620800)
    for name, shape in streams:
        frames = [packet(rng, *values) for values in shape]
        if name in study.manifest["media"]:
            (directory / (name + ".qoa")).write_bytes(b"qoaf" + bytes(4) + b"".join(frames))
    for name, record in study.manifest["media"].items():
        path = directory / (name + ".qoa")
        if name in args.inputs:
            shutil.copy2(args.inputs[name], path)
        elif "url" in record and not path.is_file():
            urllib.request.urlretrieve(record["url"], path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != record["encoded_sha256"]:
            raise ValueError(f"QOA fixture differs from the original {name} movie")
