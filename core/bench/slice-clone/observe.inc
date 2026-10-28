static size_t opens, visits, puts, cancels, closes, base_length;
static const void *initial_data, *initial_dest, *original[64], *cloned[64], *prefix_data[16];

static void reset_observer(void) {opens=visits=puts=cancels=closes=base_length=0;}
static void begin_clone(const vv_slice *input,const Scan *scan) {
    assert(opens++==0 && input->len<=64 && scan->f0.len<=16);
    assert(scan->f1==0 && scan->f2==input->len);
    initial_data=input->data;initial_dest=scan->f0.data;base_length=scan->f0.len;
    const vv_owner *src=input->data,*dst=scan->f0.data;
    for(size_t i=0;i<input->len;++i) original[i]=src[i].data;
    for(size_t i=0;i<base_length;++i) prefix_data[i]=dst[i].data;
}
static void next_original(const vv_slice *input,const Slot *slot,const vv_owner *item) {
    const vv_owner *src=input->data;
    assert(opens==1 && !closes && input->data==initial_data && slot->f0.data==initial_dest);
    assert(slot->f1==puts && puts<input->len && item==&src[puts] && item->data==original[puts]);
    ++visits;
}
static void put_clone(const vv_slice *input,const vv_owner *item,const Scan *scan) {
    const vv_owner *src=input->data,*dst=scan->f0.data;
    assert(scan->f1==puts+1 && scan->f0.len==base_length+puts+1 && scan->f0.data==initial_dest);
    assert(item->len==src[puts].len && item->len==2 && item->data[0]==src[puts].data[0] && item->data[1]==src[puts].data[1]);
    assert(dst[base_length+puts].data==item->data);
    for(size_t i=0;i<input->len;++i) assert(original[i]!=item->data);
    for(size_t i=0;i<base_length;++i) assert(prefix_data[i]!=item->data);
    for(size_t i=0;i<puts;++i) assert(cloned[i]!=item->data);
    cloned[puts++]=item->data;
}
static void cancel_clone(const Scan *scan) {
    assert(scan->f1==puts && scan->f0.len==base_length+puts && scan->f0.data==initial_dest);
    ++cancels;
}
static void finish_clone(const vv_slice *input,const vv_buffer *dest) {
    assert(opens==1 && !closes++ && dest->data==initial_dest && dest->len==base_length+puts);
    const vv_owner *src=input->data,*dst=dest->data;
    for(size_t i=0;i<input->len;++i) assert(src[i].data==original[i]);
    for(size_t i=0;i<base_length;++i) assert(dst[i].data==prefix_data[i]);
    for(size_t i=0;i<puts;++i) assert(dst[base_length+i].data==cloned[i]);
}
