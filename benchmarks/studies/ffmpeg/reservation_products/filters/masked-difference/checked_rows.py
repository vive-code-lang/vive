# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Express the two retained FFmpeg zip maps as checked byte walks for the public issuers."""
from pathlib import Path


def walk(declaration: str) -> str:
    words = declaration.split()
    split = words.index("to")
    layouts = words[4:split]
    output, worker = words[split + 1:split + 3]
    sources = [f"src{i}" for i in range(len(layouts))]
    values = [f"v{i}" for i in range(len(layouts))]
    width = 1 if output == "u8" else 2
    lines = [
        f"private proc {words[2]} in " + " ".join(s + ":bytes" for s in sources)
        + " dst:mutbytes capture:word written?:word ok = written err =",
        "  locals offset:word size:word count:word " + " ".join(v + ":word" for v in values),
        "  bytes.len size dst",
        "  set offset 0",
        "  set count 0",
        "  eq size 0 -> done next",
        "next:",
    ]
    lines.extend(f"  bytes.read {v} {s} offset {layout} ?"
                 for v, s, layout in zip(values, sources, layouts))
    lines.extend([
        f"  call {worker} " + " ".join(values) + " capture ?",
        f"  bytes.write dst offset {output} {values[0]} ?",
        "  add count count 1",
        f"  add offset offset {width}",
        "  lt offset size -> next done",
        "done: add written count 0",
        "  return ok",
        "end",
    ])
    return "\n".join(lines)


def write_program(source: Path, directory: Path) -> Path:
    lines = source.read_text().splitlines()
    result = []
    for line in lines:
        if line == "import storage":
            continue
        if line.startswith("private map "):
            result.append(walk(line))
        else:
            result.append(line)
    target = directory / source.name
    target.write_text("\n".join(result) + "\n")
    return target
