"""Original chunk exchange-block treatment for the prepared reversal interval."""

def exchange_block(c_type, lanes):
    if lanes==1:
        block=""
    else:
        # Explicit lane values permit vector loads/shuffles without exposing the representation in Vive.
        lines=[f"for (; half-k >= {lanes}; k+={lanes}) {{"]
        for i in range(lanes):
            lines.extend((f"{c_type} l{i}=front[k+{i}];",f"{c_type} r{i}=right[half-1-k-{i}];"))
        for i in range(lanes):
            lines.extend((f"front[k+{i}]=r{i};",f"right[half-1-k-{i}]=l{i};"))
        block=" ".join(lines)+" }"
    return (f"{{ size_t n=a2, half=n/2; if (half) {{ {c_type} *base=(({c_type} *)(*a0).data)+a1; "
            f"{c_type} *restrict front=base; {c_type} *restrict right=base+(n-half); size_t k=0; "+block+
            f" for (; k<half; ++k) {{ {c_type} tmp=front[k]; front[k]=right[half-1-k]; right[half-1-k]=tmp; }} }} }}")
