/* The observer reads the occupied slots in logical ring order. Copies of
   descriptors live only in this observer and never change the subject's owners. */
static PAGE_RECORD left_snapshot[256], right_snapshot[256];
static vv_buffer ring_snapshot(const DIRECTORY_RECORD *dir, PAGE_RECORD *copy) {
    const vv_slots *s=&dir->f0;
    assert(s->len<=256);
    for (size_t i=0;i<s->len;++i) {
        size_t at=(dir->f1+i)&(s->cap-1);
        assert(vv_slots_has(s,at));
        copy[i]=((const PAGE_RECORD *)s->data)[at];
    }
    return (vv_buffer){copy,s->len,s->len};
}
static void ring_begin(const DIRECTORY_RECORD *dir,uint64_t query) {
    vv_buffer b=ring_snapshot(dir,left_snapshot);
    begin_split(&b,query);
}
static void ring_end(const DIRECTORY_RECORD *low,const DIRECTORY_RECORD *high,bool ok) {
    vv_buffer l=ring_snapshot(low,left_snapshot),h={0};
    if (ok) h=ring_snapshot(high,right_snapshot);
    end_split(&l,ok?&h:NULL,ok);
}
