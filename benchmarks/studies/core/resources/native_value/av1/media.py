"""Use the original IVF streams and recreate the five malformed controls from their first packet."""
import fcntl
import shutil
import struct
import urllib.request
from .products import FORMATS
from issuers import PINS

FATE_NAMES = ("av1-1-b10-23-film_grain-50", "av1-1-b8-02-allintra", "av1-1-b8-03-sizedown",
              "decode_model", "seq_hdr_op_param_info")
BAD = {"truncated-leb": b"\x0a\x80", "forbidden": b"\x80", "missing-extension": b"\x0c",
       "eight-continued-groups": b"\x7a" + b"\x80" * 8, "overstated-size": b"\x0a\x7f\x00"}


def materialize(args, valid, malformed):
    valid.mkdir(parents=True, exist_ok=True)
    malformed.mkdir(exist_ok=True)
    seed = valid / "r210-source.ivf"
    shutil.copyfile(FORMATS / "av1" / seed.name, seed)
    for name in FATE_NAMES:
        target = valid / (name + ".ivf")
        if target.exists():
            continue
        if args.media:
            source = args.media / target.name
            if not source.exists():
                source = args.media / (name + ".mp4")
            shutil.copyfile(source, target)
        else:
            url = f"https://raw.githubusercontent.com/luke-cha/fate-suite/{PINS['fate']}/video/av1/{name}.mp4"
            with urllib.request.urlopen(url) as reply, target.open("wb") as out:
                shutil.copyfileobj(reply, out)
        if target.read_bytes()[:12] != b"DKIF\0\0 \0AV01":
            raise ValueError(f"{target.name} is not the pinned IVF stream")
    data = seed.read_bytes()
    length = int.from_bytes(data[32:36], "little")
    first = data[44:44 + length]
    for name, bad in BAD.items():
        ivf = bytearray(data[:32])
        struct.pack_into("<I", ivf, 24, 3)
        for i, packet in enumerate((first, bad, first)):
            ivf.extend(struct.pack("<IQ", len(packet), i))
            ivf.extend(packet)
        (malformed / (name + ".ivf")).write_bytes(ivf)


def prepare(args):
    root = args.build / "media"
    root.mkdir(parents=True, exist_ok=True)
    valid, malformed = root / "valid", root / "malformed"
    # The registered, CLI and header observers can prepare a shared cache concurrently.
    with (root / "prepare.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        ready = root / "ready"
        if not ready.exists():
            materialize(args, valid, malformed)
            ready.touch()
    return sorted(valid.glob("*.ivf")), sorted(malformed.glob("*.ivf"))
