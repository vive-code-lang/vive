"""Compile the ordinary wrap_words_run body with its named phase boundaries."""

from pathlib import Path


def write_source(root: Path, directory: Path) -> Path:
    boundaries = {
        "fill": (0, "refused"), "rotate": (1, "bad"), "grow": (2, "bad"),
        "drain": (3, "bad"), "done": (4, "discard_result"),
    }
    source = root / "core/bench/deque-gap/wrap_words.vive"
    lines = ['import "repo/benchmarks/cases/stdlib/queues/std_queue_wrap_phases/clock.vive" (wrap_words_mark)']
    for line in source.read_text().splitlines():
        if line.startswith("import wrap "):
            lines.append(line.replace("import wrap ", 'import "repo/core/bench/deque-gap/wrap.vive" '))
        elif line.startswith("pub proc wrap_words_run"):
            lines.append("pub proc wrap_words_phase(n:word, mode:word, phase:word, result?:word) ok = result err =")
        elif line.strip().startswith("# phase "):
            position, refused = boundaries.pop(line.strip().removeprefix("# phase "))
            if refused == "discard_result":
                lines.extend([f"  call wrap_words_mark phase {position} -> measured {refused}",
                              "discard_result:", "  drop result", "  jump refused", "measured:"])
            else:
                lines.append(f"  call wrap_words_mark phase {position} else {refused}")
        else:
            lines.append(line)
    if boundaries:
        raise ValueError(f"missing wrap_words_run phase markers: {', '.join(boundaries)}")
    path = directory / "wrap_words_phase.vive"
    path.write_text("\n".join(lines) + "\n")
    return path
