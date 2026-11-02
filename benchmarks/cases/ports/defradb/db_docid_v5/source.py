"""Derive the complete observable SHA-1 state from the original checked seed corpus."""
from hashlib import sha1
from pathlib import Path
import struct
from uuid import UUID

NAMESPACE = UUID("c94acbfa-dd53-40d0-97f3-29ce16c333fc").bytes


def write_source(root, work):
    return root / "ports/defradb/docid_v5/uuid.vive"


def write_fixtures(root, work, prepared):
    data = (prepared / "seed.frames").read_bytes()
    count, = struct.unpack_from("<I", data)
    offset = 4
    expected = bytearray()
    for _ in range(count):
        size, = struct.unpack_from("<I", data, offset)
        stored = data[offset+4:offset+20]
        name = data[offset+20:offset+20+size]
        offset += 20 + size
        message = NAMESPACE + name
        digest = sha1(message).digest()
        uuid_digest = bytearray(digest)
        uuid_digest[6] = (uuid_digest[6] & 15) | 80
        uuid_digest[8] = (uuid_digest[8] & 63) | 128
        if uuid_digest[:16] != stored:
            raise ValueError("stored UUID does not match its namespace and name")
        padded = message + b"\x80"
        padded += bytes((56-len(padded)) % 64) + struct.pack(">Q",8*len(message))
        words = list(struct.unpack(">16I",padded[-64:]))
        for i in range(16,80):
            v = words[i-3] ^ words[i-8] ^ words[i-14] ^ words[i-16]
            words.append(((v << 1) | (v >> 31)) & 0xffffffff)
        expected.extend(digest + struct.pack(">Q16I",len(message),*words[-16:]) + uuid_digest)
    (prepared / "sha1.outputs").write_bytes(expected)
