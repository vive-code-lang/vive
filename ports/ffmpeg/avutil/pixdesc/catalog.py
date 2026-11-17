"""Lay out checked pixel descriptor records in native and byte-addressable forms."""
from upstream.registration import checked_tables, c_string


def catalog(native, directory):
    pool = bytearray(b"\0")
    offsets = {b"": 0}

    def intern(label):
        if label not in offsets:
            offsets[label] = len(pool)
            pool.extend(label + b"\0")
        return offsets[label]

    def string(data, pos):
        end = data.index(0, pos)
        return data[pos:end], end + 1

    def image(data):
        return "{ " + ", ".join(map(str, data)) + " }"

    (_, _, image_data), = checked_tables(native, directory / "descriptors.vive")
    data, pos = bytes(image_data), 0
    descriptors, packed, longest_name = [], [], 0
    while pos < len(data):
        symbol, pos = string(data, pos)
        name, pos = string(data, pos)
        alias, pos = string(data, pos)
        count, cw, ch, low, high, stored = data[pos:pos + 6]
        pos += 6
        components = data[pos:pos + 5 * stored]
        pos += len(components)
        key = f"[AV_PIX_FMT_{symbol.decode()}]"
        name_ref, alias_ref = intern(name), intern(alias)
        longest_name = max(longest_name, len(name))
        fields = []
        for i in range(0, len(components), 5):
            plane, step, offset, shift, depth = components[i:i + 5]
            fields.append(image([plane, step, offset if offset < 128 else offset - 256, shift, depth]))
        desc = f".name = pd_text + {name_ref}, .nb_components = {count}, .log2_chroma_w = {cw}, .log2_chroma_h = {ch}, .flags = {low | high << 8}"
        if fields:
            desc += ", .comp = { " + ", ".join(fields) + " }"
        if alias:
            desc += f", .alias = pd_text + {alias_ref}"
        descriptors.append(f"    {key} = {{ {desc} }},")
        packed.append(f"    {key} = " + image(name_ref.to_bytes(4, "big") + alias_ref.to_bytes(4, "big")
                                               + bytes((count, cw, ch, low, high)) + components) + ",")
    labels = []
    for group, _, values in checked_tables(native, directory / "labels.vive"):
        data, pos = bytes(values), 0
        keys = bytearray()
        while pos < len(data):
            keys.extend(data[pos:pos + 2])
            label, pos = string(data, pos + 2)
            keys.extend(intern(label).to_bytes(4, "big"))
        labels.append(f"static const uint8_t {group}[] = {image(keys)};")
    return "\n".join([f"static const char pd_text[] = {c_string(pool)};",
                      f"enum {{ PD_LONGEST_NAME = {longest_name} }};",
                      "static const AVPixFmtDescriptor pd_descriptors[AV_PIX_FMT_NB] = {",
                      *descriptors, "};", "static const uint8_t pd_rows[AV_PIX_FMT_NB][33] = {",
                      *packed, "};", *labels, ""])
