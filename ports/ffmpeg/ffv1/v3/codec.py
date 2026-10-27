"""Planar FFV1 v3 packet codec. Native Vive owns the bitstream and pixels."""
import ctypes as C
from pathlib import Path
import struct


class Refused(ValueError):
    """The checked codec refused an input or a state transition."""


class Native:
    # Byte spans, input words, successful output words.
    entries = {
        "ffv3_tables": (2, 1, 1), "ffv3_model": (1, 2, 1), "ffv3_config": (9, 3, 1),
        "ffv1_slice_count": (1, 3, 1), "ffv1_slice_tail": (1, 4, 3),
        "ffv1_slice_seal": (1, 5, 1), "ffv3_open": (7, 6, 2),
        "ffv3_body_end": (4, 3, 1), "ffv3_reset": (2, 2, 1),
        "ffv3_plane": (10, 9, 1),
    }

    def __init__(self, path):
        self.lib = C.CDLL(str(Path(path).resolve()))
        self.calls = {}
        for name, (spans, words, outs) in self.entries.items():
            fn = getattr(self.lib, "vive_" + name)
            fn.argtypes = [C.c_void_p, C.c_size_t] * spans + [C.c_uint64] * words + [C.POINTER(C.c_uint64)] * outs
            fn.restype = C.c_bool
            self.calls[name] = fn

    def __call__(self, name, buffers, *words):
        args = []
        for buf in buffers:
            if not len(buf):
                args.extend((None, 0))
            elif isinstance(buf, bytes):
                args.extend((buf, len(buf)))
            else:
                args.extend(((C.c_uint8 * len(buf)).from_buffer(buf), len(buf)))
        outs = [C.c_uint64() for _ in range(self.entries[name][2])]
        if not self.calls[name](*args, *words, *(C.byref(out) for out in outs)):
            raise Refused(name)
        return tuple(out.value for out in outs)


class Codec:
    def __init__(self, native, width, height, extra=None, *, depth=8, shifts=(1, 1), coder=0,
                 grid=(1, 1), ec=1, intra=0, alpha=False):
        if not 1 <= width <= 0x7fffffff or not 1 <= height <= 0x7fffffff:
            raise Refused("invalid FFV1 dimensions")
        self.native, self.width, self.height = native, width, height
        self.defs, self.table = bytearray(512), bytearray(512)
        # FFmpeg 8.1.1's v3 encoder switches high-depth Rice to custom range.
        if extra is None and depth > 8 and coder == 0:
            coder = 2
        self.native("ffv3_tables", [self.defs, self.table], int(extra is None and coder == 2))
        self.config = bytearray(88)
        self.quant = bytearray(8 * 2560)
        self.initial = bytearray(8 * 16384 * 32)
        if extra is None:
            cols, rows = grid
            for dim, count, shift in zip((width, height), grid, shifts):
                if not 1 <= count <= dim:
                    raise Refused("invalid slice grid")
                multiple = 1 << shift
                if dim % multiple and (dim - dim * (count - 1) // count) % multiple == 0:
                    raise Refused("uncovered chroma at the end of a v3 slice")
            struct.pack_into("<12I", self.config, 0, 3, 4, coder, 0, depth, 1, *shifts, int(alpha),
                             cols - 1, rows - 1, 2)
            struct.pack_into("<2I", self.config, 80, ec, intra)
            for model in range(2):
                self.native("ffv3_model", [memoryview(self.quant)[model * 2560:(model + 1) * 2560]], depth, model)
            self.initial[:] = b"\x80" * len(self.initial)
            self.extra = self.private(b"", 1)
        else:
            self.private(extra, 0)
            self.extra = extra
        self.words = struct.unpack("<22I", self.config)
        self.coder, self.depth = self.words[2], self.words[4]
        self.shifts = ((0, 0), (self.words[6], self.words[7]), (self.words[6], self.words[7])) + (((0, 0),) if self.words[8] else ())
        self.columns, self.rows = self.words[9] + 1, self.words[10] + 1
        self.ec = self.words[20]
        self.counts = self.words[12:12 + self.words[11]]
        self.initial = self.initial[:sum(self.counts) * 32]
        self.banks = {}
        self.ready = False

    def private(self, extra, write):
        output = bytearray(len(extra) + 4096) if write else bytearray()
        size, = self.native("ffv3_config", [b"" if write else extra, output, bytearray(28), self.defs,
                                            self.table, bytearray(1088), self.config, self.quant, self.initial],
                            write, self.width, self.height)
        return bytes(output[:size])

    def framesize(self):
        return sum(self.plane_size(hs, vs)[2] for hs, vs in self.shifts)

    def plane_size(self, hs, vs):
        w = (self.width + (1 << hs) - 1) >> hs
        h = (self.height + (1 << vs) - 1) >> vs
        return w, h, w * h * (1 if self.depth == 8 else 2)

    def split(self, packet):
        count, = self.native("ffv1_slice_count", [packet], 3, self.ec, self.columns * self.rows)
        segments = []
        end = len(packet)
        for i in reversed(range(count)):
            start, size, payload = self.native("ffv1_slice_tail", [packet], end, i, 3, self.ec)
            segments.append((packet[start:start + size], payload))
            end = start
        return segments[::-1]

    def planes(self, src, dst, rc, header, key, si, image, pos, payload, write):
        sx, sy, sw, sh = struct.unpack_from("<4I", header)
        bounds = (sx, sy, sw + sx + 1, sh + sy + 1)
        x, y, width, height = struct.unpack_from("<4I", header, 40)
        ids = struct.unpack_from("<3I", header, 16)
        cell = 1 if self.depth == 8 else 2
        picture_off = 0
        work = [bytearray(2 * (width + 2)), bytearray(2 * (width + 2)), bytearray(2 * width)]
        for plane, (hs, vs) in enumerate(self.shifts):
            group = (0, 1, 1, 2)[plane]
            table = ids[group]
            slots = self.counts[table]
            identity = si, group
            if plane != 2 and key:
                first = sum(self.counts[:table]) * 32
                bank = bytearray(slots * (8 if self.coder == 0 else 32))
                self.native("ffv3_reset", [bank, memoryview(self.initial)[first:first + slots * 32]], self.coder, slots)
                self.banks[identity] = table, bank
            if identity not in self.banks or self.banks[identity][0] != table:
                raise Refused("delta slice changed context table without a keyframe")
            stride, _, size = self.plane_size(hs, vs)
            stride *= cell
            start = (y >> vs) * stride + (x >> hs) * cell
            width_p = (width + (1 << hs) - 1) >> hs
            height_p = (height + (1 << vs) - 1) >> vs
            pos, = self.native("ffv3_plane", [src, dst, rc, self.table, memoryview(self.quant)[table*2560:(table+1)*2560],
                                              self.banks[identity][1], memoryview(image)[picture_off:picture_off+size], *work],
                               width_p, height_p, start, stride, self.depth, self.coder, write, pos, payload * 8)
            picture_off += size
        used, = self.native("ffv3_body_end", [src, dst, rc, self.config], write, pos, payload)
        return used, bounds

    def decode(self, packet):
        image = bytearray(self.framesize())
        key, prior = 0, self.ready
        # A failed picture cannot supply entropy state to a following delta.
        self.ready = False
        covered = set()
        for i, (src, payload) in enumerate(self.split(packet)):
            rc, hdr = bytearray(28), bytearray(56)
            key, pos = self.native("ffv3_open", [src, b"", rc, self.table, bytearray(32), self.config, hdr],
                                   0, int(i == 0), key, self.width, self.height, payload)
            if not key and not prior:
                raise Refused("missing keyframe")
            picture, num, den = struct.unpack_from("<3I", hdr, 28)
            _, (sx, sy, ex, ey) = self.planes(src, b"", rc, hdr, key, i, image, pos, payload, 0)
            for y in range(sy, ey):
                for x in range(sx, ex):
                    if (x, y) in covered:
                        raise Refused("overlapping slices")
                    covered.add((x, y))
        if len(covered) != self.rows * self.columns:
            raise Refused("picture missing a slice")
        self.ready = True
        self.picture_structure, self.sar = picture, (num, den)
        return bytes(image), key

    def encode(self, pixels, key, context=0, sar=(0, 1), picture_structure=3):
        if len(pixels) != self.framesize() or (not key and not self.ready):
            raise Refused("frame size or missing keyframe")
        image = bytearray(pixels)
        self.ready = False
        slices = []
        for i in range(self.columns * self.rows):
            rc = bytearray(28)
            row, col = divmod(i, self.columns)
            hdr = bytearray(struct.pack("<14I", col, row, 0, 0, context, context, context, picture_structure, *sar, 0, 0, 0, 0))
            dst = bytearray(4 * len(image) + 4096)
            _, pos = self.native("ffv3_open", [b"", dst, rc, self.table, bytearray(32), self.config, hdr],
                                 1, int(i == 0), key, self.width, self.height, 0)
            used, _ = self.planes(b"", dst, rc, hdr, key, i, image, pos, 0, 1)
            size, = self.native("ffv1_slice_seal", [dst], used, i, 3, self.ec, 0)
            slices.append(dst[:size])
        self.ready = True
        return b"".join(slices)
