"""Original vector exchange-block treatment for the prepared reversal interval."""

def exchange_block(c_type, lanes):
    words = lanes
    width = 1 if c_type == "uint64_t" else 2
    elements = words // width
    order = [i*width+j for i in reversed(range(elements)) for j in range(width)]
    indices = ",".join(map(str,order))
    return (f"{{ size_t n=a2, half=n/2; if (half) {{ {c_type} *base=(({c_type} *)(*a0).data)+a1; "
            f"{c_type} *front=base, *right=base+(n-half); size_t k=0; "
            f"typedef uint64_t block __attribute__((vector_size({8*words}))); "
            f"for (; half-k>={elements}; k+={elements}) {{ block l,r; "
            f"memcpy(&l,front+k,sizeof(l)); memcpy(&r,right+half-k-{elements},sizeof(r)); "
            f"block rl=__builtin_shufflevector(l,l,{indices}), rr=__builtin_shufflevector(r,r,{indices}); "
            f"memcpy(front+k,&rr,sizeof(rr)); memcpy(right+half-k-{elements},&rl,sizeof(rl)); }} "
            "for (; k<half; ++k) { "+f"{c_type} tmp=front[k]; front[k]=right[half-1-k]; right[half-1-k]=tmp; }} }} }}")
