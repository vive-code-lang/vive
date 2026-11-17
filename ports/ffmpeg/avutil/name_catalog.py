"""Generate permanent C string storage from ordered Surface enum tables."""
from upstream.registration import checked_tables, c_string


def catalog_header(native, source, stem):
    groups = {name: bytes(values).split(b"\0")[:-1] for name, _, values in checked_tables(native, source)}
    pool = bytearray(groups.pop(stem + "_fallback")[0] + b"\0")
    offsets = {}
    lines = []
    for group, entries in groups.items():
        indices = bytearray()
        for label in entries:
            if label not in offsets:
                offsets[label] = len(pool)
                pool.extend(label + b"\0")
            indices.extend(offsets[label].to_bytes(4, "big"))
        lines.append(f"static const uint8_t {group}[] = {{ {', '.join(map(str, indices))} }};")
    lines.extend((f"static const char {stem}_labels[] = {c_string(pool)};",
                  f"enum {{ {stem.upper()}_LONGEST_NAME = {max(map(len, offsets))} }};"))
    return "\n".join(lines) + "\n"
