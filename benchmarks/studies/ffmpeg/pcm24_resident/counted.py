"""Give the shipping PCM map an element induction while retaining every checked operation."""


def element_induction(unit):
    source = unit.read_text()
    edits = (
        ("  uint64_t s3;", "  uint64_t sample;\n  uint64_t s3;"),
        ("L6: s6 = UINT64_C(0); goto L7;", "L6: sample = 0; s6 = UINT64_C(0); goto L7;"),
        ("L8: if (s6 < s3) goto L9; goto L41;", "L8: if (sample < s4) goto L9; goto L41;"),
        ("L40: goto L8;", "L40: ++sample; goto L8;"),
    )
    for old, new in edits:
        if source.count(old) != 1:
            raise ValueError(f"{unit.name} has no unique frozen loop operation {old}")
        source = source.replace(old, new)
    unit.write_text(source)
