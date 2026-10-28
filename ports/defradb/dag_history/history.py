"""Print an ancestor-first plan for unsigned Defra document blocks."""

import argparse
import ctypes
from pathlib import Path
import struct
import sys


Byte = ctypes.c_uint8
Word = ctypes.c_uint64
View = [ctypes.POINTER(Byte), ctypes.c_size_t]
OutWord = ctypes.POINTER(Word)
U64 = struct.Struct("<Q")
ERRORS = {1: "missing", 2: "invalid", 3: "cycle", 4: "depth", 5: "fuel"}


def buffer(data):
    return (Byte * len(data)).from_buffer_copy(data)


def words(values):
    return buffer(b"".join(U64.pack(i) for i in values))


class History:
    def __init__(self, library):
        self.lib = ctypes.CDLL(str(Path(library).resolve()))
        signatures = {
            "vive_document_block_cid": View * 3,
            "vive_dependency_offsets": View * 2 + [OutWord],
            "vive_causal_order": View * 3 + [Word, Word, Word] + View * 3 + [OutWord] * 3,
        }
        for name, args in signatures.items():
            entry = getattr(self.lib, name)
            entry.argtypes = args
            entry.restype = ctypes.c_bool

    def identify(self, data):
        work, frame = (Byte * 136)(), (Byte * 36)()
        if not self.lib.vive_document_block_cid(data, len(data), work, len(work), frame, len(frame)):
            raise RuntimeError("could not generate the block CID")
        return bytes(frame)

    def dependencies(self, data):
        # Each admitted edge occupies more wire bytes than its 8-byte output offset.
        offsets, count = (Byte * len(data))(), Word()
        if not self.lib.vive_dependency_offsets(data, len(data), offsets, len(offsets), ctypes.byref(count)):
            return None
        return [bytes(data[at:at + 36]) for (at,) in U64.iter_unpack(bytes(offsets[:8 * count.value]))]

    def plan(self, root, blocks, max_depth, fuel):
        # Root and missing references get IDs, so Vive can report the precise failed CID.
        ids = {root: 0}
        parsed = {}
        for body in blocks:
            data = buffer(body)
            frame = self.identify(data)
            if frame in parsed:
                continue
            ids.setdefault(frame, len(ids))
            children = self.dependencies(data)
            parsed[frame] = children
            for child in children or ():
                ids.setdefault(child, len(ids))

        frames = list(ids)
        available, offsets, edges = [], [0], []
        for frame in frames:
            if frame not in parsed:
                available.append(0)
            elif parsed[frame] is None:
                available.append(2)
            else:
                available.append(1)
                edges.extend(ids[child] for child in parsed[frame])
            offsets.append(len(edges))
        n = len(frames)
        availability, row_offsets, targets = buffer(bytes(available)), words(offsets), words(edges)
        marks, stack, order = (Byte * n)(), (Byte * (16 * n))(), (Byte * (8 * n))()
        status, count, problem = Word(), Word(), Word()
        if not self.lib.vive_causal_order(
            availability, len(availability), row_offsets, len(row_offsets), targets, len(targets),
            ids[root], max_depth, fuel, marks, len(marks), stack, len(stack), order, len(order),
            ctypes.byref(status), ctypes.byref(count), ctypes.byref(problem),
        ):
            raise RuntimeError("invalid history workspace")
        if status.value:
            return ERRORS[status.value], frames[problem.value], []
        return None, root, [frames[i] for (i,) in U64.iter_unpack(bytes(order[:8 * count.value]))]


def cid(text):
    try:
        frame = bytes.fromhex(text)
    except ValueError as error:
        raise argparse.ArgumentTypeError("expected a hexadecimal CID frame") from error
    if len(frame) != 36 or frame[:4] != bytes.fromhex("01711220"):
        raise argparse.ArgumentTypeError("expected a CIDv1 DAG-CBOR SHA-256 frame")
    return frame


def budget(text):
    n = int(text)
    if not 0 <= n < 1 << 64:
        raise argparse.ArgumentTypeError("expected an unsigned 64-bit limit")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", required=True, type=Path)
    parser.add_argument("--max-depth", required=True, type=budget)
    parser.add_argument("--fuel", required=True, type=budget)
    parser.add_argument("root", type=cid)
    parser.add_argument("blocks", nargs="*", type=Path)
    args = parser.parse_args()
    try:
        history = History(args.library)
        error, problem, ready = history.plan(
            args.root, (path.read_bytes() for path in args.blocks), args.max_depth, args.fuel
        )
    except OSError as exc:
        print(exc, file=sys.stderr)
        return 2
    if error:
        print(f"{error}\t{problem.hex()}", file=sys.stderr)
        return 1
    for frame in ready:
        print(frame.hex())
    return 0


if __name__ == "__main__":
    sys.exit(main())
