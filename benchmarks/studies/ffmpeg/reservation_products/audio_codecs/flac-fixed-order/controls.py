"""Apply the measured extent and owner-header controls to the prior checked FLAC worker."""
DECL="static inline bool vv_p_24(vv_owner *restrict a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4)"


def control(source, role):
    start=source.index(DECL+" {")
    end=source.index("\n}\n",start)+2
    original=source[start:end]
    if role=="snapshot":
        worker=original.replace("  uint64_t s5;", "  uint64_t *const payload = a0->data;\n"
                                "  const size_t length = a0->len;\n  uint64_t s5;")
        worker=worker.replace("(*a0).len","length").replace("(*a0).data","payload")
        return source[:start]+worker+source[end:]
    head=DECL.replace("static inline bool vv_p_24","static __attribute__((always_inline)) inline bool vv_fixed_body")[:-1]+", bool full)"
    body=original[len(DECL):].replace("if (!(s5 < (*a0).len))","if (!full && !(s5 < (*a0).len))")
    invoke=lambda order,full:f"vv_fixed_body(a0, a1, {order}, a3, a4, {full})"
    fallback="return "+invoke("a2","false")+";"
    if role=="wrapped":
        guard=fallback
    elif role=="extent":
        guard="if (a1 <= a0->len) return "+invoke("a2","true")+";\n  "+fallback
    else:
        full="false" if role=="order" else "true"
        cases=[f"case {n}: return {invoke(str(n),full)};" for n in range(5)]
        cases.append("default: return "+invoke("a2",full)+";")
        dispatch="switch (a2) {\n    "+"\n    ".join(cases)+"\n  }"
        guard=dispatch if role=="order" else "if (a1 <= a0->len) {\n    "+dispatch+"\n  }\n  "+fallback
    wrapper=DECL+" {\n  "+guard+"\n}"
    return source[:start]+head+body+"\n\n"+wrapper+source[end:]
