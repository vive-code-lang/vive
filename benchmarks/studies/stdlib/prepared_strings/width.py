"""Reconstruct the four original emitted-C shifted-word equality screens."""

SIGNATURE = 'static inline bool vv_p_42(const vv_slice *restrict a0, const vv_slice *restrict a1, uint64_t a2, uint64_t a3, uint64_t *restrict a4) {'


def body(group):
    return f'''
  if (a3 == 0 || a3 >= 8 || a0->len != a2 || a1->len <= a2) return false;
  const uint64_t *left=a0->data, *right=a1->data;
  const unsigned shift=(unsigned)a3*8, inverse=64-shift;
  size_t i=0, n=a0->len;
  for (; n-i >= {group}; i+={group}) {{
    uint64_t different=0;
    for (size_t j=0; j<{group}; ++j) {{
      uint64_t value=(right[i+j] << shift) | (right[i+j+1] >> inverse);
      different |= value ^ left[i+j];
    }}
    if (different) {{ *a4=0; return true; }}
  }}
  for (; i<n; ++i) {{
    if (left[i]!=((right[i] << shift) | (right[i+1] >> inverse))) {{ *a4=0; return true; }}
  }}
  *a4=1; return true;'''


def apply(unit, group):
    original = unit.read_text()
    start = original.index(SIGNATURE) + len(SIGNATURE)
    end = original.index("\n}", start)
    unit.write_text(original[:start] + body(group) + original[end:])
