struct original_item { uint64_t tag; const void *payload; };
struct bank { const void *data; size_t size,capacity; struct original_item items[64]; };
static struct bank left_bank,right_bank;
static unsigned entered, before_attempts, before_events, inspected, moved, expected_success;
static struct original_item read_at(const vv_buffer *buf,size_t i) {
#ifdef OWNED
    const vv_owner *p=&((const vv_owner*)buf->data)[i];
    assert(p->len==2 && p->data[1]==(p->data[0]^90));
    return (struct original_item){p->data[0],p->data};
#else
    return (struct original_item){((const uint64_t*)buf->data)[i],NULL};
#endif
}
static void snapshot(struct bank *b,const vv_buffer *buf) {
    b->data=buf->data;b->size=buf->len;b->capacity=buf->cap;assert(buf->len<=64);
    for(size_t i=0;i<buf->len;++i)b->items[i]=read_at(buf,i);
}
static void verify(const struct bank *b,const vv_buffer *buf) {
    assert(buf->data==b->data && buf->len==b->size && buf->cap==b->capacity);
    for(size_t i=0;i<buf->len;++i) {
        struct original_item actual=read_at(buf,i);
        assert(actual.tag==b->items[i].tag && actual.payload==b->items[i].payload);++inspected;
    }
}
static void open_range(const vv_buffer *left,uint64_t a,uint64_t b,const vv_buffer *right,uint64_t c,uint64_t d,unsigned mode) {
    assert(!entered++);before_attempts=attempts;before_events=n_events;snapshot(&left_bank,left);
    if(right)snapshot(&right_bank,right);
    if(mode==2) {
        expected_success=a<=b && b<=left->len && c<=left->len && b-a<=left->len-c;
        if(expected_success) { moved=(unsigned)(b-a);memmove(left_bank.items+c,left_bank.items+a,moved*sizeof(left_bank.items[0])); }
        return;
    }
    const size_t right_len=right?right->len:left->len;
    expected_success=a<=b && b<=left->len && c<=d && d<=right_len && b-a==d-c && (right || a==b || b<=c || d<=a);
    if(!expected_success)return;
    moved=(unsigned)(b-a);
    struct bank *dest=right?&right_bank:&left_bank;
    for(size_t i=0;i<moved;++i){struct original_item v=left_bank.items[a+i];left_bank.items[a+i]=dest->items[c+i];dest->items[c+i]=v;}
}
static void close_range(const vv_buffer *left,const vv_buffer *right,bool ok) {
    assert(entered==1 && expected_success==(unsigned)ok && attempts==before_attempts && n_events==before_events);
    verify(&left_bank,left);if(right)verify(&right_bank,right);
}
