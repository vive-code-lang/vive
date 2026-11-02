"""Counterfactuals for the fitted-row branch in the frozen generated C."""

def field_tail(source, name, control):
    if name == "links":
        if control != "unsigned-extent":
            return source
        marker = "static inline bool vv_p_0(const vv_bytes a0, uint64_t *restrict a1) {"
        if source.count(marker) != 1: raise ValueError("unexpected link validator worker")
        return source.replace(marker, marker+"\n  (*a1) = a0.len != 0 && a0.len % 12 == 0; return true;")
    if control == "unsigned-extent":
        return source
    marker = "if (tail >= UINT64_C(6)) {"
    if source.count(marker) != 1:
        raise ValueError(f"{name} has no unique six-byte fitted-row prefix")
    if control == "short-tail":
        missing = "pos" if name == "root_partial" else "UINT64_C(177)"
        advance = "" if name == "root_partial" else "(*a2) = pos + 2;"
        fast = f"""if (tail < 6) {{
  if (tail >= 2) {{
    const uint8_t *p = a0.data + (size_t)pos;
    (*a4) = ((uint64_t)p[0] << 8) | p[1];
    {advance}
  }} else {{ (*a4) = {missing}; }}
  return true;
}}
"""
    elif control == "residual":
        advance = " + 2" if name != "root_partial" else ""
        if name == "root_partial":
            missing = "(*a4) = stop;"
        else:
            missing = """if (stop == pos) { (*a4) = UINT64_C(177); }
    else {
      const uint8_t *q = a0.data + (size_t)stop - 4;
      (*a4) = (uint64_t)q[0] | ((uint64_t)q[1] << 8) | ((uint64_t)q[2] << 16) | ((uint64_t)q[3] << 24);
    }"""
        fast = f"""const uint64_t suffix = tail < 6 ? tail : tail % 6;
const uint64_t stop = pos + (tail - suffix);
if (stop < limit) {{
  if (suffix >= 2) {{
    const uint8_t *p = a0.data + (size_t)stop;
    (*a4) = ((uint64_t)p[0] << 8) | p[1];
    (*a2) = stop{advance};
  }} else {{
    {missing}
    (*a2) = stop;
  }}
  return true;
}}
"""
    else:
        value = "(*a4) = 1;" if name != "last_record" else """const uint8_t *p = a0.data + (size_t)(*a2) - 4;
  (*a4) = (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24);"""
        fast = f"""const uint64_t required_rows = 1 + (limit - 1 - pos) / 6;
if (required_rows <= tail / 6) {{
  (*a2) = pos + required_rows * 6;
  {value}
  return true;
}}
"""
    return source.replace(marker,fast+marker)
