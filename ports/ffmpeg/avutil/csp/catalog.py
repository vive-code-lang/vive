"""Provide stable C addresses for the checked color-space tables."""
from upstream.registration import checked_tables


def header(native, source):
    tables = {name: values for name, _, values in checked_tables(native, source)}

    def rows(values, width):
        return zip(*[iter(values)] * width, strict=True)

    def rational(n, d=100000):
        signed = n if n < 1 << 31 else n - (1 << 32)
        return f"{{ {signed}, {d} }}"

    lines = ["static const AVLumaCoefficients fcsp_luma[] = {"]
    for _, r, g, b in rows(tables["csp_luma"][:-1], 4):
        lines.append("    { " + ", ".join(map(rational, (r, g, b))) + " },")
    lines.extend(["};", "static const AVColorPrimariesDesc fcsp_primaries[] = {"])
    whites = list(rows(tables["csp_white"], 4))
    for _, wp, *rgb in rows(tables["csp_primaries"][:-1], 8):
        x, dx, y, dy = whites[wp]
        white = f"{{ {rational(x, dx)}, {rational(y, dy)} }}"
        values = ", ".join(f"{{ {rational(x)}, {rational(y)} }}" for x, y in rows(rgb, 2))
        lines.append(f"    {{ {white}, {{ {values} }} }},")
    return "\n".join([*lines, "};", ""])
