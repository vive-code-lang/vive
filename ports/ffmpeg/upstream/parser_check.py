"""Compare a public parser's packet, metadata and diagnostic observations."""
from pathlib import Path
import argparse
import shlex
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def observe(build, client, codec, tape):
    recipe = ("include ffbuild/config.mak\nclient:\n"
              f"\t$(CC) -I. -Isrc {shlex.quote(str(HERE / 'parser_client.c'))} "
              "$(LDFLAGS) libavcodec/libavcodec.a libavutil/libavutil.a "
              "$(EXTRALIBS-avcodec) $(EXTRALIBS-avutil) $(EXTRALIBS) "
              f"-o {shlex.quote(str(client))}\n")
    subprocess.run(["make", "-s", "-f", "-", "client"], cwd=build, input=recipe,
                   text=True, check=True)
    with tape.open("rb") as packets:
        return subprocess.check_output([client, codec], stdin=packets)


def main(codec, packets):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("samples", type=Path, nargs="*")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        client, tape = Path(work) / "client", Path(work) / "packets"
        with tape.open("wb") as stream:
            for tag, packet in packets(args.samples):
                stream.write(struct.pack(">II", tag, len(packet)))
                stream.write(packet)
        stock = observe(args.stock.resolve(), client, codec, tape)
        if observe(args.vive.resolve(), client, codec, tape) != stock:
            raise SystemExit(f"{codec} parser traces differ")
        count = sum(line.startswith(b"parse ") for line in stock.splitlines())
        print(f"{count} public {codec} parser calls matched")
