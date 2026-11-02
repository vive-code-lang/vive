"""Identify registered FFmpeg prediction slots from their linked function symbols."""
import subprocess


def functions(executable, *, scalar=False, prefix=()):
    symbols = {}
    for line in subprocess.check_output(["nm", "-n", executable], text=True).splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[1] in ("T", "t"):
            symbols[int(fields[0], 16)] = fields[2].lstrip("_")
    base = next(address for address, name in symbols.items() if name == "ff_h264_pred_init")
    arguments = [*prefix, executable, *(["scalar"] if scalar else [])]
    rows = subprocess.check_output(arguments, text=True).splitlines()
    return {tuple(row.split()[:4]): symbols[base + int(row.split()[4])] for row in rows}


def compare(stock, selected, portable, *, prefix=()):
    optimized = functions(stock, prefix=prefix)
    reference = functions(stock, scalar=True, prefix=prefix)
    checked = functions(selected, prefix=prefix)
    observed = functions(portable, prefix=prefix)
    rows = []
    for slot, stock_symbol in optimized.items():
        checked_symbol = checked[slot]
        changed = checked_symbol != stock_symbol
        expected = reference[slot] if changed else stock_symbol
        if observed[slot] != expected:
            raise ValueError(f"{slot} selected {observed[slot]}, expected {expected}")
        rows.append({"depth": int(slot[0]), "chroma": int(slot[1]), "table": slot[2],
                     "index": int(slot[3]), "stock": stock_symbol, "checked": checked_symbol,
                     "portable": observed[slot], "selected": changed})
    return rows
