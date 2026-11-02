int call_merge(void *vec, size_t nv, uint64_t *src, size_t ns, uint64_t *dst, size_t nd,
               uint64_t first, uint64_t middle, uint64_t end) {
    vv_buffer v={.data=vec,.len=nv,.cap=nv}; vv_owner s={src,ns}, d={dst,nd};
    return vv_p_4(&v,&s,&d,&first,&middle,&end);
}
