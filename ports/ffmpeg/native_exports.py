"""Emit the port's procedure-named C files from checked Vive source modules."""
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "core/tools"))
from native_artifacts import export_local, export_many, publish_header as _publish_header
from native_build_inputs import locked, publish_if_changed


def native_order_procedures(cc, names):
    """Select Surface procedures for the target compiler's native buffer layout."""
    probe = "#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__\nbig\n#endif\n"
    order = subprocess.check_output([cc, "-E", "-P", "-x", "c", "-"], input=probe, text=True)
    return {name: name + "_be" for name in names} if order.strip() == "big" else {}


def export_arguments(names, procedures, value_roots):
    if names is None:
        return ["--public-prefix", "vive_"]
    arguments = []
    values = []
    for name in names:
        symbol = "vive_" + name
        arguments.extend((procedures.get(name, name), symbol))
        if name in value_roots:
            values.extend(("--value-root", symbol))
    return arguments + values


def export_sources(native, out, groups, *, procedures=None, value_roots=(), grants=(), cwd=None, batch=True):
    procedures = procedures or {}
    out.mkdir(parents=True, exist_ok=True)
    generated = []
    with tempfile.TemporaryDirectory(dir=out) as temp:
        staging = Path(temp)
        for source, names in groups:
            names = tuple(names)
            batches = [names] if batch else [(name,) for name in names]
            for selection in batches:
                entries = export_arguments(selection, procedures, value_roots)
                subprocess.run([native, "export-many", source, staging, *entries, *grants],
                               cwd=cwd, check=True)
            for filename, destination in _destinations(names).items():
                product = staging / filename
                if filename.endswith(".c") or product.exists():
                    publish_if_changed(out / destination, product.read_bytes())
                    product.unlink()
                else:
                    (out / destination).unlink(missing_ok=True)
            generated.extend(out / (name + ".c") for name in names)
    return generated


def _destinations(names):
    destinations = {}
    for name in names or ():
        stem = "vive_" + name
        destinations[stem + ".c"] = name + ".c"
        destinations[stem + ".h"] = "value-results/" + stem + ".h"
        destinations[stem + ".providers.h"] = "provider-headers/" + stem + ".h"
    return destinations


def export_interface(native, out, source, names, *, procedures=None, value_roots=(), grants=(), cwd=None):
    """Export one checked group in the port's native build layout."""
    entries = export_arguments(names, procedures or {}, value_roots)
    return export_many(native, source, out, [*entries, *grants], destinations=_destinations(names), cwd=cwd)


def publish_header(directory, file, names):
    _publish_header(directory, file, ("vive_" + name for name in names))
