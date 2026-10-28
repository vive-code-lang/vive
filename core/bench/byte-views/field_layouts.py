"""Packed byte-field fixtures shared by the reference and native checks."""
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
LAYOUTS = [(1, "little", "u8")] + [
    (size, order, f"u{size * 8}{suffix}")
    for size in (2, 3, 4, 6, 8) for order, suffix in (("little", "le"), ("big", "be"))
]
DATA = bytes.fromhex("81f405ea346bc91e0082bf7a")
MAX = (1 << 64) - 1


def export_fields(compiler, source, work, names):
    pairs = [(name, "vive_" + name) for name in names]
    with tempfile.TemporaryDirectory(dir=work) as staging:
        args = [arg for pair in pairs for arg in pair]
        subprocess.run([compiler, "export-many", source, staging, *args], check=True)
        units = []
        for name, symbol in pairs:
            unit = work / (name + ".c")
            (Path(staging) / (symbol + ".c")).replace(unit)
            units.append(unit)
        return units
