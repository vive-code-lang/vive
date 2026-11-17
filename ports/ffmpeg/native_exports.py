"""Emit the port's procedure-named C files from checked Vive source modules."""
from pathlib import Path
import subprocess
import tempfile


def native_order_procedures(cc, names):
    """Select Surface procedures for the target compiler's native buffer layout."""
    probe = "#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__\nbig\n#endif\n"
    order = subprocess.check_output([cc, "-E", "-P", "-x", "c", "-"], input=probe, text=True)
    return {name: name + "_be" for name in names} if order.strip() == "big" else {}


def export_arguments(names, procedures, value_roots):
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
            for name in names:
                symbol = "vive_" + name
                path = out / (name + ".c")
                (staging / (symbol + ".c")).replace(path)
                header = out / "value-results" / (symbol + ".h")
                if name in value_roots:
                    header.parent.mkdir(exist_ok=True)
                    (staging / (symbol + ".h")).replace(header)
                else:
                    header.unlink(missing_ok=True)
                provider = staging / (symbol + ".providers.h")
                public = out / "provider-headers" / (symbol + ".h")
                if provider.exists():
                    public.parent.mkdir(exist_ok=True)
                    provider.replace(public)
                else:
                    public.unlink(missing_ok=True)
                generated.append(path)
    return generated
